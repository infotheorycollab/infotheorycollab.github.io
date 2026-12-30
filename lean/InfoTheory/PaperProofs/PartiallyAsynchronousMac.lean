import Lean
import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Interleaving
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterExact2
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalGrid
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedShortGrid
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.PhaseConverse
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileBound
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileComputability2
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedProfileSolver
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollapseAchievability4
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollapseConverse
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollapseSharpness
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedAsyncRayCoverage
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionMac
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionAsymptotics
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionRegions
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionTDMA
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ZeroErrorCollision
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.XorPairAndQuarter
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.XorFixedK

/-!
# Partially Asynchronous Multiple-Access Channels: Top-Level Paper Proof Entry Module

Formalizes and connects every stated lemma, proposition, and theorem in the manuscript
`partially-asynchronous-mac` (`paper/partially-asynchronous-mac/main.tex`):

- **Lemma 1 (`lem:interleaving`):** `lemma1_interleaving_part1`, `lemma1_interleaving_part2`
- **Theorem 1 (`thm:multiletter`):** `theorem1_exact`, `theorem1_rat_region`, `theorem1_rat_ray`,
  `theorem1_uniform_lower_semicomputable_rational`
- **Lemma 2 (`lem:phase-converse`):** `lemma2_phase_converse`, `lemma2_phase_converse_inf`
- **Theorem 2 (`thm:profile-bound`):** `theorem2_sandwich`, `theorem2_upper_bound`,
  `theorem2_upper_approx_sandwich`, `theorem2_rank_le_one_operational`
- **Theorem 3 (`thm:collapse`):** `theorem3_part1`, `theorem3_part2_collapse`,
  `theorem3_part3_sharpness`
- **Proposition 1 (`prop:collision`):** `proposition1_part1_scaling`,
  `proposition1_part2_bounds`, `proposition1_part3_operational`,
  `proposition1_part4_operational`
- **Theorem 4 (`thm:xor`):** `theorem4_xor_part1_operational`, `theorem4_xor_part2`

Ends with a `run_cmd` axiom audit verifying that every exported theorem depends exclusively on
the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.PartiallyAsynchronousMac
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant (decodeBudgetRational)

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Helper Bridges: Operational Achievability → Informed Achievability & Ray Upper Bound -/

private lemma pam_zero_achievable {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsPartAsyncMacAchievable W α 0 0 := by
  refine ⟨le_rfl, le_rfl, fun ε hε => ⟨1, le_rfl, fun n hn => ?_⟩⟩
  have hM1 : max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
  let enc₁ : Fin (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))) → Fin n → X₁ :=
    fun _ _ => Classical.arbitrary X₁
  let enc₂ : Fin (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))) → Fin n → X₂ :=
    fun _ _ => Classical.arbitrary X₂
  let dec : (Fin (n + min (Nat.floor (α * (n : ℝ))) (n - 1)) → Y) →
      Fin (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))) ×
      Fin (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))) :=
    fun _ => (⟨0, by omega⟩, ⟨0, by omega⟩)
  refine ⟨enc₁, enc₂, dec, fun d₁ d₂ hd₁ hd₂ => ?_⟩
  have hd : min (Nat.floor (α * (n : ℝ))) (n - 1) < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have herr0 : asyncMacBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ = 0 := by
    unfold asyncMacBlockError
    have hsum0 : ∀ (m₁p m₁c m₁n m₂p m₂c m₂n : Fin (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))))
        (y : Fin (n + min (Nat.floor (α * (n : ℝ))) (n - 1)) → Y),
        (if dec y ≠ (m₁c, m₂c) then
          (W.power _).trans (fun t => (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ t,
            shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ t)) y else 0) = 0 := by
      intro m₁p m₁c m₁n m₂p m₂c m₂n y
      have h1 : m₁c = ⟨0, by omega⟩ := Fin.ext (by have := m₁c.isLt; omega)
      have h2 : m₂c = ⟨0, by omega⟩ := Fin.ext (by have := m₂c.isLt; omega)
      simp [dec, h1, h2]
    simp [hsum0]
  linarith

private lemma pam_inf_ray_mem_le_profileUpperBound
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α w₁ w₂ R : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hmem : (w₁ * R, w₂ * R) ∈ partAsyncMacInfCapacityRegion W α) :
    R ≤ profileUpperBound W α w₁ w₂ := by
  let f : ℝ × ℝ → ℝ := fun r => min (r.1 / w₁) (r.2 / w₂)
  have hf : Continuous f :=
    (continuous_fst.div_const w₁).min (continuous_snd.div_const w₂)
  have hclosed : IsClosed {r : ℝ × ℝ | f r ≤ profileUpperBound W α w₁ w₂} :=
    isClosed_le hf continuous_const
  have hle : partAsyncMacInfCapacityRegion W α ⊆
      {r : ℝ × ℝ | f r ≤ profileUpperBound W α w₁ w₂} := by
    apply closure_minimal _ hclosed
    intro r hr
    change IsPartAsyncMacInfAchievable W α r.1 r.2 at hr
    change f r ≤ profileUpperBound W α w₁ w₂
    apply theorem2_upper_bound_of_le W hα0 hα1 hw₁ hw₂ _ _ hr
    · rw [mul_comm, ← le_div_iff₀ hw₁]
      exact min_le_left _ _
    · rw [mul_comm, ← le_div_iff₀ hw₂]
      exact min_le_right _ _
  have h := hle hmem
  change min (w₁ * R / w₁) (w₂ * R / w₂) ≤ _ at h
  rw [mul_div_cancel_left₀ _ hw₁.ne', mul_div_cancel_left₀ _ hw₂.ne', min_self] at h
  exact h

/-- Theorem 2(1) for the closure of the entire informed achievable region. -/
theorem theorem2_inf_ray_upper_bound
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α w₁ w₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    partAsyncMacInfRayCapacity W α w₁ w₂ ≤ profileUpperBound W α w₁ w₂ := by
  apply csSup_le
  · refine ⟨0, le_rfl, subset_closure ?_⟩
    rw [mul_zero, mul_zero]
    exact partAsyncMacAchievable_to_inf W (pam_zero_achievable W hα0 hα1)
  · exact fun _ h => pam_inf_ray_mem_le_profileUpperBound W hα0 hα1 hw₁ hw₂ h.2

private lemma pam_ray_mem_le_profileUpperBound
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α w₁ w₂ R : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hmem : (w₁ * R, w₂ * R) ∈ partAsyncMacCapacityRegion W α) :
    R ≤ profileUpperBound W α w₁ w₂ :=
  pam_inf_ray_mem_le_profileUpperBound W hα0 hα1 hw₁ hw₂
    (partAsyncMacCapacityRegion_subset_inf W α hmem)

/-! ### Theorem 2: Operational `α Δ` Sandwich & Rank-≤ 1 Exactness -/

/-- **Theorem 2(1) (Operational `α Δ` Sandwich):**
    For every finite DM-MAC `W`, `α ∈ (0, 1)`, and positive weights `w₁, w₂ > 0`,
    `0 ≤ U(W, α, w₁, w₂) - C_ray(W, α, w₁, w₂) ≤ α * Δ(W) / min(w₁, w₂)`. -/
theorem theorem2_sandwich (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α w₁ w₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    0 ≤ profileUpperBound W α w₁ w₂ - partAsyncMacRayCapacity W α w₁ w₂ ∧
    profileUpperBound W α w₁ w₂ - partAsyncMacRayCapacity W α w₁ w₂ ≤
      α * condDepParam W / min w₁ w₂ := by
  have hr_le_U : ∀ r, r ∈ { R : ℝ | 0 ≤ R ∧ (w₁ * R, w₂ * R) ∈ partAsyncMacCapacityRegion W α } →
      r ≤ profileUpperBound W α w₁ w₂ := fun _ ⟨_, hrmem⟩ =>
    pam_ray_mem_le_profileUpperBound W hα0 hα1 hw₁ hw₂ hrmem
  have hle_U : partAsyncMacRayCapacity W α w₁ w₂ ≤ profileUpperBound W α w₁ w₂ := by
    unfold partAsyncMacRayCapacity
    exact csSup_le ⟨0, le_rfl, subset_closure (by rw [mul_zero, mul_zero]; exact pam_zero_achievable W hα0 hα1)⟩ hr_le_U
  have hge_low : profileUpperBound W α w₁ w₂ - α * condDepParam W / min w₁ w₂ ≤
      partAsyncMacRayCapacity W α w₁ w₂ := by
    by_cases hpos : profileUpperBound W α w₁ w₂ - α * condDepParam W / min w₁ w₂ ≤ 0
    · have h0_le : 0 ≤ partAsyncMacRayCapacity W α w₁ w₂ :=
        le_csSup ⟨profileUpperBound W α w₁ w₂, hr_le_U⟩
          ⟨le_rfl, subset_closure (by rw [mul_zero, mul_zero]; exact pam_zero_achievable W hα0 hα1)⟩
      linarith
    · push Not at hpos
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let R := max 0 (profileUpperBound W α w₁ w₂ - α * condDepParam W / min w₁ w₂ - ε)
      have hR0 : 0 ≤ R := le_max_left _ _
      have hR_lt : R < profileUpperBound W α w₁ w₂ - α * condDepParam W / min w₁ w₂ :=
        max_lt hpos (by linarith)
      have hmem : (w₁ * R, w₂ * R) ∈ partAsyncMacCapacityRegion W α := by
        rw [theorem1_exact hmc W hα0 hα1]
        exact theorem2_lower_bound_multiletter W hα0 hα1 hw₁ hw₂ hR0 hR_lt
      have hR_le : R ≤ partAsyncMacRayCapacity W α w₁ w₂ :=
        le_csSup ⟨profileUpperBound W α w₁ w₂, hr_le_U⟩ ⟨hR0, hmem⟩
      have hgeR : profileUpperBound W α w₁ w₂ - α * condDepParam W / min w₁ w₂ - ε ≤ R := le_max_right _ _
      linarith
  exact ⟨sub_nonneg.mpr hle_U, by linarith⟩

/-- **Theorem 2(3) (Operational Rank-≤ 1 Exactness):**
    If every output slice matrix `W(y | ·, ·)` has rank `≤ 1`, then `Δ(W) = 0` and the
    computable phase-profile bound is exact: `C_ray(W, α, w₁, w₂) = U(W, α, w₁, w₂)`. -/
theorem theorem2_rank_le_one_operational (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (hrank : ∀ y : Y, (outputSliceMatrix W y).rank ≤ 1)
    {α w₁ w₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    condDepParam W = 0 ∧ partAsyncMacRayCapacity W α w₁ w₂ = profileUpperBound W α w₁ w₂ := by
  have hΔ : condDepParam W = 0 := (theorem2_rank_le_one_exact W hrank hα0 hα1 hw₁ hw₂).1
  have hsand := theorem2_sandwich hmc W hα0 hα1 hw₁ hw₂
  rw [hΔ, mul_zero, zero_div] at hsand
  exact ⟨hΔ, by linarith⟩

/-- Theorem 2(3) for both observation windows. -/
theorem theorem2_rank_le_one_windows (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (hrank : ∀ y : Y, (outputSliceMatrix W y).rank ≤ 1)
    {α w₁ w₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    partAsyncMacRayCapacity W α w₁ w₂ = partAsyncMacInfRayCapacity W α w₁ w₂ ∧
    partAsyncMacInfRayCapacity W α w₁ w₂ = profileUpperBound W α w₁ w₂ := by
  have heq := (theorem2_rank_le_one_operational hmc W hrank hα0 hα1 hw₁ hw₂).2
  have hle := theorem2_inf_ray_upper_bound W hα0 hα1 hw₁ hw₂
  have hge : partAsyncMacRayCapacity W α w₁ w₂ ≤ partAsyncMacInfRayCapacity W α w₁ w₂ := by
    apply csSup_le
    · refine ⟨0, le_rfl, subset_closure ?_⟩
      rw [mul_zero, mul_zero]
      exact pam_zero_achievable W hα0 hα1
    · intro r hr
      apply le_csSup
      · exact ⟨profileUpperBound W α w₁ w₂, fun _ h =>
          pam_inf_ray_mem_le_profileUpperBound W hα0 hα1 hw₁ hw₂ h.2⟩
      · exact ⟨hr.1, partAsyncMacCapacityRegion_subset_inf W α hr.2⟩
  exact ⟨le_antisymm hge (hle.trans_eq heq.symm), le_antisymm hle (heq.symm.trans_le hge)⟩

open InfoTheory.PaperProofs.MacMaxErrorSwitching.FiniteErrorTables (encodeWeights) in
/-- Theorem 2(3) transports the same profile solver to the two positive ray capacities. -/
theorem theorem2_rank_le_one_uniform_brackets (hmc : McDiarmid1989Input) :
    ∃ solve : CodedProfileInput × ℕ → ℕ × ℕ, Computable solve ∧
      ∀ {k₁ k₂ kY a b w₁ w₂ ε : ℕ}
        (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY))
        (p : (Fin k₁ × Fin k₂) → Fin kY → ℚ),
        (∀ x y, (p x y : ℝ) = W.trans x y) →
        (∀ y, (outputSliceMatrix W y).rank ≤ 1) →
        0 < k₁ → 0 < k₂ → 0 < kY → 0 < a → a < b →
        0 < decodeBudgetRational w₁ → 0 < decodeBudgetRational w₂ →
        0 < decodeBudgetRational ε →
        let z : CodedProfileInput :=
          (encodeWeights (rationalTransitionWeights p), (k₁, k₂, kY), (a, b), (w₁, w₂))
        let bracket := solve (z, ε)
        let α := (a : ℝ) / b
        let w₁R := (decodeBudgetRational w₁ : ℝ)
        let w₂R := (decodeBudgetRational w₂ : ℝ)
        let u := profileUpperBound W α w₁R w₂R
        partAsyncMacRayCapacity W α w₁R w₂R = u ∧
          partAsyncMacInfRayCapacity W α w₁R w₂R = u ∧
          (decodeBudgetRational bracket.1 : ℝ) ≤ u ∧ u ≤ (decodeBudgetRational bracket.2 : ℝ) ∧
          decodeBudgetRational bracket.2 - decodeBudgetRational bracket.1 < decodeBudgetRational ε := by
  obtain ⟨solve, hsolve, hbrackets⟩ := uniform_coded_profile_brackets
  refine ⟨solve, hsolve, ?_⟩
  intro k₁ k₂ kY a b w₁ w₂ ε W p hp hrank hk₁ hk₂ hkY ha hab hw₁ hw₂ hε
  letI : Nonempty (Fin k₁) := ⟨⟨0, hk₁⟩⟩
  letI : Nonempty (Fin k₂) := ⟨⟨0, hk₂⟩⟩
  letI : Nonempty (Fin kY) := ⟨⟨0, hkY⟩⟩
  let α := (a : ℝ) / b
  have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (ha.trans hab)
  have hα0 : 0 < α := div_pos (by exact_mod_cast ha) hb
  have hα1 : α < 1 := (div_lt_one hb).2 (by exact_mod_cast hab)
  have h₁ : (0 : ℝ) < (decodeBudgetRational w₁ : ℝ) := by exact_mod_cast hw₁
  have h₂ : (0 : ℝ) < (decodeBudgetRational w₂ : ℝ) := by exact_mod_cast hw₂
  obtain ⟨hwindows, hinf⟩ := theorem2_rank_le_one_windows hmc W hrank hα0 hα1 h₁ h₂
  exact ⟨hwindows.trans hinf, hinf, hbrackets W p hp hk₁ hk₂ hkY ha hab hw₁ hw₂ hε⟩

/-! ### Theorem 3: Universal Collapse at `α ≥ 1/2` and Sharpness via `W_K` -/

/-- **Theorem 3(2) (Universal Collapse at `α ≥ 1/2`):**
    For every finite DM-MAC `W` and every `α ∈ [1/2, 1)`, assuming `FarkasKoi2014Input W` and
    `McDiarmid1989Input`, `C_α(W) = C_async(W)`. -/
theorem theorem3_part2_collapse
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (hfk : FarkasKoi2014Input W) (hmc : McDiarmid1989Input)
    {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) :
    partAsyncMacCapacityRegion W α = cAsync W :=
  Set.Subset.antisymm
    (theorem3_collapse_converse W hα_half hα1)
    (theorem3_part1 W hfk hmc (by linarith) hα1)

/-- Theorem 3(2) identifies both capacity regions with the asynchronous single-letter region. -/
theorem theorem3_part2_collapse_windows
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (hfk : FarkasKoi2014Input W) (hmc : McDiarmid1989Input)
    {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) :
    partAsyncMacCapacityRegion W α = partAsyncMacInfCapacityRegion W α ∧
    partAsyncMacInfCapacityRegion W α = cAsync W := by
  have hop := theorem3_part2_collapse W hfk hmc hα_half hα1
  have hinf : partAsyncMacInfCapacityRegion W α = cAsync W :=
    Set.Subset.antisymm (theorem3_collapse_inf_converse W hα_half hα1)
      (by rw [← hop]; exact partAsyncMacCapacityRegion_subset_inf W α)
  exact ⟨hop.trans hinf.symm, hinf⟩

/-- Theorem 3(2) gives a single computable bracket for both ray capacities at half-delay and above. -/
theorem theorem3_part2_uniform_brackets (hmc : McDiarmid1989Input) :
    ∃ solve : (CodedAsyncRayInput × (ℕ × ℕ)) × ℕ → ℕ × ℕ, Computable solve ∧
      ∀ {k₁ k₂ kY a b w₁ w₂ ε : ℕ}
        (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (hfk : FarkasKoi2014Input W)
        (p : (Fin k₁ × Fin k₂) → Fin kY → ℚ),
        (∀ x y, (p x y : ℝ) = W.trans x y) →
        0 < k₁ → 0 < k₂ → 0 < kY → a < b → (1 / 2 : ℝ) ≤ (a : ℝ) / b →
        0 < decodeBudgetRational w₁ → 0 < decodeBudgetRational w₂ →
        0 < decodeBudgetRational ε →
        let z := encodeCodedAsyncRayInput (rationalTransitionWeights p) w₁ w₂
        let bracket := solve ((z, (a, b)), ε)
        let α := (a : ℝ) / b
        let w₁R := (decodeBudgetRational w₁ : ℝ)
        let w₂R := (decodeBudgetRational w₂ : ℝ)
        let c := cAsyncRay W w₁R w₂R
        partAsyncMacRayCapacity W α w₁R w₂R = c ∧
          partAsyncMacInfRayCapacity W α w₁R w₂R = c ∧
          (decodeBudgetRational bracket.1 : ℝ) ≤ c ∧ c ≤ (decodeBudgetRational bracket.2 : ℝ) ∧
          (decodeBudgetRational bracket.2 : ℝ) - (decodeBudgetRational bracket.1 : ℝ) <
            (decodeBudgetRational ε : ℝ) := by
  have hsolve : Primrec
      (fun z : (CodedAsyncRayInput × (ℕ × ℕ)) × ℕ => codedAsyncRaySolve z.1.1 z.2) :=
    codedAsyncRaySolve_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  refine ⟨_, hsolve.to_comp, ?_⟩
  intro k₁ k₂ kY a b w₁ w₂ ε W hfk p hp hk₁ hk₂ hkY hab hhalf hw₁ hw₂ hε
  letI : NeZero k₁ := ⟨hk₁.ne'⟩
  letI : NeZero k₂ := ⟨hk₂.ne'⟩
  letI : NeZero kY := ⟨hkY.ne'⟩
  letI : Nonempty (Fin k₁) := ⟨⟨0, hk₁⟩⟩
  letI : Nonempty (Fin k₂) := ⟨⟨0, hk₂⟩⟩
  letI : Nonempty (Fin kY) := ⟨⟨0, hkY⟩⟩
  let α := (a : ℝ) / b
  let w₁R := (decodeBudgetRational w₁ : ℝ)
  let w₂R := (decodeBudgetRational w₂ : ℝ)
  have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hα1 : α < 1 := (div_lt_one hb).2 (by exact_mod_cast hab)
  obtain ⟨hreg, hinf⟩ := theorem3_part2_collapse_windows W hfk hmc hhalf hα1
  have hRay : partAsyncMacRayCapacity W α w₁R w₂R = cAsyncRay W w₁R w₂R := by
    unfold partAsyncMacRayCapacity cAsyncRay
    rw [hreg, hinf]
  have hInfRay : partAsyncMacInfRayCapacity W α w₁R w₂R = cAsyncRay W w₁R w₂R := by
    unfold partAsyncMacInfRayCapacity cAsyncRay
    rw [hinf]
  have h₁ : (0 : ℝ) < (decodeBudgetRational w₁ : ℝ) := by exact_mod_cast hw₁
  have h₂ : (0 : ℝ) < (decodeBudgetRational w₂ : ℝ) := by exact_mod_cast hw₂
  have htol : (0 : ℝ) < (decodeBudgetRational ε : ℝ) := by exact_mod_cast hε
  exact ⟨hRay, hInfRay, codedAsyncRaySolve_rational_correct W p hp h₁ h₂ htol⟩

/-- **Theorem 3(3) (Sharpness of `α = 1/2` via `W_K`):**
    For every `α ∈ (0, 1/2)` and every `K ≥ 2` with `log₂ K > 2(1/2 + α) / ((1/2 - α) ln 2)`,
    the operational symmetric ray capacity of the collision MAC `W_K` strictly exceeds its
    totally asynchronous ray capacity:
    `C_async_ray(W_K, 1, 1) < C_ray(W_K, α, 1, 1)`. -/
theorem theorem3_part3_sharpness (hmc : McDiarmid1989Input)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {K : ℕ} (hK : 2 ≤ K)
    (hL : 2 * (1 / 2 + α) / ((1 / 2 - α) * Real.log 2) < log2 (K : ℝ)) :
    cAsyncRay (collisionMac K) 1 1 < partAsyncMacRayCapacity (collisionMac K) α 1 1 := by
  have hrank : ∀ y : Fin (2 * K + 2), (outputSliceMatrix (collisionMac K) y).rank ≤ 1 :=
    (hasRankLeOneSlices_iff_matrix_rank (collisionMac K)).mp (collisionMac_rank_le_one K)
  have hexact := (theorem2_rank_le_one_operational hmc (collisionMac K) hrank hα0 (by linarith)
    one_pos one_pos).2
  rw [hexact, collisionMac_rAsync (K := K) (by omega)]
  exact theorem3_sharpness_profile hα0 hα1 hK hL

/-! ### Proposition 1: Collision MAC `W_K` Scaling, Bounds, Separation, and Table II -/

private theorem collisionOperationalRay_eq_profile (hmc : McDiarmid1989Input)
    (K : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    partAsyncMacRayCapacity (collisionMac K) α 1 1 = profileUpperBound (collisionMac K) α 1 1 := by
  have hrank : ∀ y : Fin (2 * K + 2), (outputSliceMatrix (collisionMac K) y).rank ≤ 1 :=
    (hasRankLeOneSlices_iff_matrix_rank (collisionMac K)).mp (collisionMac_rank_le_one K)
  exact (theorem2_rank_le_one_operational hmc (collisionMac K) hrank hα0 hα1 one_pos one_pos).2

/-- Proposition 1(2), nonconvexity and strict inclusion for sufficiently large alphabets. -/
theorem proposition1_part2_operational_regions (hmc : McDiarmid1989Input)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀,
      (¬ Convex ℝ (partAsyncMacCapacityRegion (collisionMac K) α)) ∧
      partAsyncMacCapacityRegion (collisionMac K) α ⊂ cSync (collisionMac K) :=
  proposition1_part2_large_alphabet_regions hα0 hα1
    (fun K _ => collisionOperationalRay_eq_profile hmc K hα0 hα1)

/-- Proposition 1(3), exact strict three-way separation and nonconvexity. -/
theorem proposition1_part3_operational_regions
    (hfk : FarkasKoi2014Input (collisionMac 4096)) (hmc : McDiarmid1989Input) :
    cAsync (collisionMac 4096) ⊂ partAsyncMacCapacityRegion (collisionMac 4096) (3 / 20) ∧
    partAsyncMacCapacityRegion (collisionMac 4096) (3 / 20) ⊂ cSync (collisionMac 4096) ∧
    ¬ Convex ℝ (partAsyncMacCapacityRegion (collisionMac 4096) (3 / 20)) :=
  proposition1_part3_regions hfk hmc
    (collisionOperationalRay_eq_profile hmc 4096 (by norm_num) (by norm_num))

/-- Proposition 1(4), unbounded rate gain on each certified TDMA-beating interval. -/
theorem proposition1_part4_operational_divergence (hmc : McDiarmid1989Input) {α : ℝ}
    (hinterval :
      (5 / 34 < α ∧ α ≤ 3 / 17) ∨
      (9500283 / 10 ^ 8 < α ∧ α ≤ 1 / 10) ∨
      (475021 / 5500000 < α ∧ α ≤ 1 / 11) ∨
      (8250103 / 10 ^ 8 < α ∧ α ≤ 17 / 200)) :
    Filter.Tendsto (fun K : ℕ =>
      partAsyncMacRayCapacity (collisionMac K) α 1 1 - (1 / 2 - α) * log2 (K : ℝ))
      Filter.atTop Filter.atTop := by
  have hα0 : 0 < α := by rcases hinterval with h | h | h | h <;> linarith
  have hα1 : α < 1 := by rcases hinterval with h | h | h | h <;> linarith
  exact proposition1_part4_divergence hinterval
    (fun K _ => collisionOperationalRay_eq_profile hmc K hα0 hα1)

/-- **Proposition 1(1) (Operational `W_K` Scaling & Zero-Error Codes):**
    For every `K ≥ 2` and `α ∈ (0, 1)`, setting `L = log₂ K`,
    `L * c*(α) ≤ C_ray(W_K, α, 1, 1) ≤ 1 + L * c*(α)`, the coordinate axes are operationally
    achievable with zero error, as are `((λ - α) L, (1 - λ - α) L)` for `α < λ < 1 - α`. -/
theorem proposition1_part1_scaling (hmc : McDiarmid1989Input)
    {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    log2 (K : ℝ) * cStar α ≤ partAsyncMacRayCapacity (collisionMac K) α 1 1 ∧
    partAsyncMacRayCapacity (collisionMac K) α 1 1 ≤ 1 + log2 (K : ℝ) * cStar α ∧
    ((log2 (K : ℝ), 0) ∈ partAsyncMacCapacityRegion (collisionMac K) α ∧
     (0, log2 (K : ℝ)) ∈ partAsyncMacCapacityRegion (collisionMac K) α) ∧
    (α < 1 / 2 → ∀ lam : ℝ, α < lam → lam < 1 - α →
      ((lam - α) * log2 (K : ℝ), (1 - lam - α) * log2 (K : ℝ)) ∈ partAsyncMacCapacityRegion (collisionMac K) α) := by
  rw [collisionOperationalRay_eq_profile hmc K hα0 hα1]
  have hsand := collisionMac_profile_cStar_sandwich hK hα0 hα1
  exact ⟨hsand.1, hsand.2, collisionMac_axes_mem hK hα0 hα1, fun hα_half lam h0 h1 =>
    collisionMac_tdma_mem hK hα0 hα_half h0 h1⟩

/-- **Proposition 1(2) (Properties & Analytic Upper Bounds on `c*(α)`):**
    `c*(α)` is non-increasing, bounded below by `1/4`, bounded above by both the
    subadditivity bound `m*(E_α)` and the Fourier bound `(1 + η_α) / 4` with `η_α < 1`. -/
theorem proposition1_part2_bounds :
    (∀ {α₁ α₂ : ℝ}, 0 ≤ α₁ → α₁ ≤ α₂ → cStar α₂ ≤ cStar α₁) ∧
    (∀ {α : ℝ}, 0 ≤ α → (1 / 4 : ℝ) ≤ cStar α) ∧
    (∀ {α : ℝ}, 0 < α → α < 1 / 2 → cStar α ≤ mStar (E_alpha α)) ∧
    (∀ {α : ℝ}, 0 < α → α < 1 / 2 → cStar α ≤ (1 + etaAlpha α) / 4) ∧
    (∀ {α : ℝ}, 0 < α → etaAlpha α < 1) :=
  ⟨fun h0 hle => cStar_antitone h0 hle,
   fun h0 => cStar_ge_quarter h0,
   fun h0 h1 => cStar_le_mStar_E_alpha h0 h1,
   fun h0 h1 => cStar_le_fourier h0 h1,
   fun h0 => etaAlpha_lt_one h0⟩

/-- **Proposition 1(3) (Operational Strict Four-Way Separation for `W_{4096}`, `α = 3/20`):**
    `C_async_ray(W_{4096}, 1, 1) = 4 < 4.2 ≤ C_ray(W_{4096}, 3/20, 1, 1) ≤ 5.96072 < 6 < 6.000176 < (1/2) log₂ 4097`. -/
theorem proposition1_part3_operational (hmc : McDiarmid1989Input) :
    cAsyncRay (collisionMac 4096) 1 1 = 4 ∧
    (4 : ℝ) < 42 / 10 ∧
    (42 / 10 : ℝ) ≤ partAsyncMacRayCapacity (collisionMac 4096) (3 / 20) 1 1 ∧
    partAsyncMacRayCapacity (collisionMac 4096) (3 / 20) 1 1 ≤ 596072 / 100000 ∧
    (596072 / 100000 : ℝ) < 6 ∧
    (6 : ℝ) < 6000176 / 1000000 ∧
    (6000176 / 1000000 : ℝ) < (1 / 2 : ℝ) * log2 4097 := by
  rw [collisionOperationalRay_eq_profile hmc 4096 (by norm_num) (by norm_num)]
  exact proposition1_part3_separation

/-- **Proposition 1(4) (Table II TDMA-Beating Profiles & Operational `W_K` Link):**
    All four certified Table II rational step-profiles beat `1/2 - α` across their monotonicity
    intervals (including `α = 1/12`), and hence strictly beat `L(1/2 - α)` operationally for
    every `W_K` (`K ≥ 2`). -/
theorem proposition1_part4_operational (hmc : McDiarmid1989Input) :
    (6 / 17 : ℝ) ≤ cStar (3 / 17) ∧
    (40499717 / 10 ^ 8 : ℝ) ≤ cStar (1 / 10) ∧
    (2274979 / 5500000 : ℝ) ≤ cStar (1 / 11) ∧
    (41749897 / 10 ^ 8 : ℝ) ≤ cStar (17 / 200) ∧
    (∀ (α' : ℝ) (K : ℕ), 2 ≤ K →
      ((5 / 34 < α' ∧ α' ≤ 3 / 17) ∨
       (9500283 / 10 ^ 8 < α' ∧ α' ≤ 1 / 10) ∨
       (475021 / 5500000 < α' ∧ α' ≤ 1 / 11) ∨
       (8250103 / 10 ^ 8 < α' ∧ α' ≤ 17 / 200)) →
      log2 (K : ℝ) * (1 / 2 - α') < partAsyncMacRayCapacity (collisionMac K) α' 1 1) ∧
    (∀ K : ℕ, 2 ≤ K →
      log2 (K : ℝ) * (1 / 2 - (1 / 12 : ℝ)) < partAsyncMacRayCapacity (collisionMac K) (1 / 12) 1 1) := by
  have hp4 := proposition1_part4_tdma_beaten
  refine ⟨hp4.1, hp4.2.1, hp4.2.2.1, hp4.2.2.2.1, ?_, ?_⟩
  · intro α' K hK hα'
    have hbeat : 1 / 2 - α' < cStar α' := hp4.2.2.2.2.1 α' hα'
    have hα0 : 0 < α' := by rcases hα' with h | h | h | h <;> linarith
    have hα1 : α' < 1 := by rcases hα' with h | h | h | h <;> linarith
    have hL_pos : 0 < log2 (K : ℝ) := by
      unfold log2
      exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < K))) (Real.log_pos one_lt_two)
    have hlow := (proposition1_part1_scaling hmc hK hα0 hα1).1
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hbeat hL_pos) hlow
  · intro K hK
    have hbeat : 1 / 2 - (1 / 12 : ℝ) < cStar (1 / 12) := hp4.2.2.2.2.2
    have hL_pos : 0 < log2 (K : ℝ) := by
      unfold log2
      exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < K))) (Real.log_pos one_lt_two)
    have hlow := (proposition1_part1_scaling hmc hK (by norm_num : (0 : ℝ) < 1 / 12) (by norm_num)).1
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hbeat hL_pos) hlow

/-! ### Theorem 4: Binary XOR Correlated Pair Code & Sharp `α = 1/4` Product-Law Threshold -/

/-- **Theorem 4(1) (Operational Correlated Pair Code for Binary XOR MAC):**
    For every rational `α = a / b ∈ (0, 1)`, the operational symmetric ray capacity of the
    binary XOR MAC is `1/2`, with the lower bound achieved by the correlated pair-code laws. -/
theorem theorem4_xor_part1_operational (hmc : McDiarmid1989Input)
    (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    partAsyncMacRayCapacity xorMac ((a : ℝ) / (b : ℝ)) 1 1 = 1 / 2 := by
  have hα0 : 0 < (a : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (by omega))
  have hα1 : (a : ℝ) / (b : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hab)
  apply le_antisymm
  · -- Upper bound: `C_ray(xorMac, a/b, 1, 1) ≤ U(xorMac, a/b, 1, 1) ≤ 1 / 2`!
    have hle_U : partAsyncMacRayCapacity xorMac ((a : ℝ) / (b : ℝ)) 1 1 ≤
        profileUpperBound xorMac ((a : ℝ) / (b : ℝ)) 1 1 := by
      linarith [(theorem2_sandwich hmc xorMac hα0 hα1 one_pos one_pos).1]
    refine le_trans hle_U ?_
    unfold profileUpperBound
    refine csSup_le ?_ ?_
    · let p0 : PhaseProfile Bool := { val := fun _ => ProbDist.uniform, periodic := fun _ => rfl, measurable := fun _ => measurable_const }
      exact ⟨_, p0, p0, rfl⟩
    · rintro _ ⟨p, q, rfl⟩
      have hs12 := Finset.inf'_le (f := fun S : SubsetId =>
        sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ (a : ℝ) / (b : ℝ) ∧ v = (1 / weightSum S 1 1) * profileIntegral xorMac S p q δ })
        (Finset.mem_univ SubsetId.s12)
      refine le_trans hs12 ?_
      have h0_mem : (1 / weightSum SubsetId.s12 1 1) * profileIntegral xorMac .s12 p q 0 ∈
          { v : ℝ | ∃ δ : ℝ, |δ| ≤ (a : ℝ) / (b : ℝ) ∧ v = (1 / weightSum SubsetId.s12 1 1) * profileIntegral xorMac .s12 p q δ } :=
        ⟨0, by simp [hα0.le], rfl⟩
      have hbdd : BddBelow { v : ℝ | ∃ δ : ℝ, |δ| ≤ (a : ℝ) / (b : ℝ) ∧
          v = (1 / weightSum SubsetId.s12 1 1) * profileIntegral xorMac .s12 p q δ } :=
        ⟨0, by
          rintro _ ⟨δ, _, rfl⟩
          refine mul_nonneg (by unfold weightSum rateSum; norm_num) ?_
          unfold profileIntegral
          exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => macF_S_nonneg xorMac .s12 _ _⟩
      refine le_trans (csInf_le hbdd h0_mem) ?_
      have hw12 : weightSum SubsetId.s12 1 1 = 2 := by unfold weightSum rateSum; norm_num
      rw [hw12]
      have hint_le : profileIntegral xorMac .s12 p q 0 ≤ 1 := by
        unfold profileIntegral
        have hbd : ∀ t : ℝ, macF_S xorMac .s12 (p.val t) (q.val (t + 0)) ≤ 1 := fun t => by
          have hle := macF_S_le_log2_card xorMac .s12 (p.val t) (q.val (t + 0))
          have hcard : log2 (Fintype.card Bool : ℝ) = 1 := by
            simp only [Fintype.card_bool, Nat.cast_ofNat]; unfold log2; exact div_self (Real.log_pos one_lt_two).ne'
          linarith
        by_cases hint : IntervalIntegrable (fun t => macF_S xorMac .s12 (p.val t) (q.val (t + 0))) MeasureTheory.volume 0 1
        · calc ∫ t in (0 : ℝ)..1, macF_S xorMac .s12 (p.val t) (q.val (t + 0))
              ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
                intervalIntegral.integral_mono_on (by norm_num) hint
                  intervalIntegrable_const (fun t _ => hbd t)
            _ = 1 := by simp
        · rw [intervalIntegral.integral_undef hint]; norm_num
      linarith
  · -- Lower bound: take `m = 2 * h` with `h = (k + 1) * b` and apply `xorPair_shortJ_bounds` + `theorem1_exact`!
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * ε))
    let h := (k + 1) * b
    have hh1 : 1 ≤ h := Nat.mul_pos (Nat.succ_pos k) (by omega)
    let m := 2 * h
    have hm1 : 1 ≤ m := by omega
    have hfl : Nat.floor (((a : ℝ) / (b : ℝ)) * (m : ℝ)) = 2 * (k + 1) * a := by
      have hmul : ((a : ℝ) / (b : ℝ)) * (m : ℝ) = ((2 * (k + 1) * a : ℕ) : ℝ) := by
        dsimp only [m, h]; push_cast
        have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hb0]
      rw [hmul, Nat.floor_natCast]
    have hd_lt : 2 * (k + 1) * a < 2 * h := by
      dsimp only [h]
      have := Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < 2 * (k + 1))
      linarith
    haveI : Nonempty (Fin h → Bool) := ⟨fun _ => false⟩
    let P₁ : ProbDist (Fin (2 * h) → Bool) := (ProbDist.uniform (α := Fin h → Bool)).map xorPairEnc1
    let P₂ : ProbDist (Fin (2 * h) → Bool) := (ProbDist.uniform (α := Fin h → Bool)).map xorPairEnc2
    have hR_val : 0 ≤ ((h : ℝ) - 1) / (2 * (h : ℝ)) := by
      have hh1R : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh1
      exact div_nonneg (by linarith) (by positivity)
    have hmem : (1 * (((h : ℝ) - 1) / (2 * (h : ℝ))), 1 * (((h : ℝ) - 1) / (2 * (h : ℝ)))) ∈
        partAsyncMacCapacityRegion xorMac ((a : ℝ) / (b : ℝ)) := by
      rw [theorem1_exact hmc xorMac hα0 hα1]
      apply subset_closure
      refine ⟨by linarith, by linarith, m, hm1, P₁, P₂, fun S => ?_⟩
      have hF_eq : shortF_S xorMac ((a : ℝ) / (b : ℝ)) hα0 hα1 m hm1 P₁ P₂ S =
          (1 / (2 * (h : ℝ))) * shortMinJ_S xorMac hd_lt P₁ P₂ S := by
        unfold shortF_S
        have hθ0 : ((a : ℝ) / (b : ℝ)) * (m : ℝ) - (Nat.floor (((a : ℝ) / (b : ℝ)) * (m : ℝ)) : ℝ) = 0 := by
          rw [hfl]; dsimp only [m, h]; push_cast
          have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hb0]; ring
        dsimp only
        rw [hθ0, sub_zero]
        have hmR : (1 : ℝ) / (m : ℝ) = 1 / (2 * (h : ℝ)) := by
          have : (m : ℝ) = 2 * (h : ℝ) := by dsimp only [m]; push_cast; ring
          rw [this]
        rw [hmR]
        congr 1
        revert hd_lt; rw [← hfl]; intro hd'; rfl
      rw [hF_eq]
      have hmin_ge : ∀ (S' : SubsetId),
          (match S' with | .s1 => (h : ℝ) - 1 | .s2 => (h : ℝ) - 1 | .s12 => 2 * (h : ℝ) - 1) ≤
          shortMinJ_S xorMac hd_lt P₁ P₂ S' := fun S' => by
        unfold shortMinJ_S
        refine Finset.le_inf' _ _ fun e _ => ?_
        have hb := xorPair_shortJ_bounds hh1 hd_lt e.1.val e.2.val
          (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)
        cases S'
        · dsimp only; linarith [hb.1]
        · exact hb.2.1
        · exact hb.2.2
      have hhpos : (0 : ℝ) < 2 * (h : ℝ) := by positivity
      cases S with
      | s1 =>
        unfold rateSum; simp only [one_mul]
        have := hmin_ge .s1; dsimp only at this
        rw [show ((h : ℝ) - 1) / (2 * (h : ℝ)) = 1 / (2 * (h : ℝ)) * ((h : ℝ) - 1) by ring]
        exact mul_le_mul_of_nonneg_left this (div_nonneg zero_le_one hhpos.le)
      | s2 =>
        unfold rateSum; simp only [one_mul]
        have := hmin_ge .s2; dsimp only at this
        rw [show ((h : ℝ) - 1) / (2 * (h : ℝ)) = 1 / (2 * (h : ℝ)) * ((h : ℝ) - 1) by ring]
        exact mul_le_mul_of_nonneg_left this (div_nonneg zero_le_one hhpos.le)
      | s12 =>
        unfold rateSum; simp only [one_mul]
        have := hmin_ge .s12; dsimp only at this
        have h2 : ((h : ℝ) - 1) / (2 * (h : ℝ)) + ((h : ℝ) - 1) / (2 * (h : ℝ)) ≤
            1 / (2 * (h : ℝ)) * (2 * (h : ℝ) - 1) := by field_simp [hhpos.ne']; linarith
        exact le_trans h2 (mul_le_mul_of_nonneg_left this (div_nonneg zero_le_one hhpos.le))
    have hle_ray : ((h : ℝ) - 1) / (2 * (h : ℝ)) ≤ partAsyncMacRayCapacity xorMac ((a : ℝ) / (b : ℝ)) 1 1 := by
      unfold partAsyncMacRayCapacity
      refine le_csSup ?_ ⟨hR_val, hmem⟩
      exact ⟨profileUpperBound xorMac ((a : ℝ) / (b : ℝ)) 1 1, fun _ ⟨_, hrmem⟩ =>
        pam_ray_mem_le_profileUpperBound xorMac hα0 hα1 one_pos one_pos hrmem⟩
    have hdiff : 1 / 2 - 1 / (2 * (h : ℝ)) = ((h : ℝ) - 1) / (2 * (h : ℝ)) := by
      have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
      field_simp [hhpos.ne']
    have h1h : 1 / (2 * (h : ℝ)) < ε := by
      have hh_ge : (k : ℝ) < (h : ℝ) := by
        have : k < (k + 1) * b := by nlinarith
        exact_mod_cast this
      have hk' : 1 / (2 * ε) < (h : ℝ) := lt_trans hk hh_ge
      have hk'' : 1 < (h : ℝ) * (2 * ε) := (div_lt_iff₀ (by positivity)).mp hk'
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith

/-! ### Axiom Audit Guard -/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name :=
    [ ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.lemma1_interleaving_part1
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.lemma1_interleaving_part2
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem1_exact
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem1_rat_region
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.rationalDelayFraction_eq_zero_of_dvd
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem1_rat_ray
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem1_lower_semicomputable
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem1_rational_grid_lower_sequence
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem1_uniform_lower_semicomputable
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem1_uniform_lower_semicomputable_rational
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.lemma2_phase_converse
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.lemma2_phase_converse_inf
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.partAsyncMacCapacityRegion_subset_inf
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem2_sandwich
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem2_upper_bound
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem2_inf_ray_upper_bound
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem2_upper_approx_sandwich
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem2_rank_le_one_operational
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.condDepParam_eq_zero_iff_rank_le_one
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.hasRankLeOneSlices_iff_matrix_rank
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem2_rank_le_one_windows
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.uniform_coded_profile_brackets
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem2_rank_le_one_uniform_brackets
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem3_part1
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem3_part2_collapse
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem3_part2_collapse_windows
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem3_part2_uniform_brackets
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem3_part3_sharpness
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.collisionMac_rAsync
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.proposition1_part1_scaling
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.cStar_ge_max_tdma
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.collisionMac_axis1_zeroError
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.collisionMac_axis2_zeroError
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.collisionMac_tdma_zeroError
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.proposition1_part2_bounds
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.proposition1_part2_analytic_bounds
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.proposition1_part2_small_alpha
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.proposition1_part2_operational_regions
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.proposition1_part3_operational
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.proposition1_part3_operational_regions
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.separation_integer_ineq
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.proposition1_part4_operational
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.twoSlotTdma_value
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.proposition1_part4_threshold
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.proposition1_part4_operational_divergence
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.table2_outward_bounds
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem4_xor_part1_operational
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem4_xor_part1_pair_code
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.xorPair_exact_recovery
    , ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem4_xor_part2
    ]
  for name in targets do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      if ax ∉ allowed then
        throwError "Declaration {name} depends on non-standard axiom: {ax}"
  logInfo m!"Axiom audit passed for all {targets.length} top-level declarations (only standard Lean axioms)."

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
