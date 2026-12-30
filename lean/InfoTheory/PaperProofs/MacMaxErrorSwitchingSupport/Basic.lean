import InfoTheory.Problems.MacDeterministicMaximalErrorCapacity
import InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity
import InfoTheory.Bridge.NetworkIT
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Lemma 1: Structural Properties of the Deterministic Maximal-Error MAC Capacity Region

Formalizes Lemma 1 (`lem:basic`) of `mac-maximal-error-switching` directly on the frozen objects
`IsMacMaxErrorAchievable` and `macMaxErrorRayCapacity` of
`InfoTheory.Problems.MacDeterministicMaximalErrorCapacity`, together with the link to the
average-error operational region `InfoTheory.Bridge.macOperationalRegion`:

* `macMaxErrorRegion`: the set `{ p : ℝ × ℝ | IsMacMaxErrorAchievable W p.1 p.2 }`.
* `macMaxError_downward_closed`: Lemma 1(a), downward closure of `IsMacMaxErrorAchievable`.
* `macMaxError_approx_timesharing` & `convex_closure_macMaxErrorRegion`: Lemma 1(b), approximate
  time-sharing and convexity of `closure (macMaxErrorRegion W)`.
* `macMaxErrorRayCapacity_closure`: Lemma 1(c), ray-closure invariance.
* `macMaxError_det_zero_error`: Lemma 1(d), for deterministic channels `e_max < 1 → e_max = 0`.
* `macMaxError_subset_macOperationalRegion`: `closure (macMaxErrorRegion W) ⊆ macOperationalRegion W`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- The deterministic maximal-error achievable rate region `C_max(W) ⊆ ℝ²`. -/
def macMaxErrorRegion (W : DMC (X₁ × X₂) Y) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | IsMacMaxErrorAchievable W p.1 p.2 }

/-! ### Helper lemmas for message counts and code restriction -/

lemma max_one_floor_rpow_pos (n : ℕ) (R : ℝ) :
    0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma max_one_floor_rpow_mono {n : ℕ} {R' R : ℝ} (h : R' ≤ R) :
    Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R'))) ≤
      Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) := by
  refine max_le_max le_rfl (Nat.floor_mono ?_)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))

/-- Restricting encoders to smaller message sets `M₁' ≤ M₁`, `M₂' ≤ M₂` cannot increase
    any message pair's error probability. -/
lemma macMsgPairError_restrict (W : DMC (X₁ × X₂) Y) {n M₁ M₂ M₁' M₂' : ℕ}
    (hM₁' : 0 < M₁') (hM₂' : 0 < M₂') (h1 : M₁' ≤ M₁) (h2 : M₂' ≤ M₂)
    (f₁ : Fin M₁ → Fin n → X₁) (f₂ : Fin M₂ → Fin n → X₂)
    (dec : (Fin n → Y) → Fin M₁ × Fin M₂) :
    ∃ (g₁ : Fin M₁' → Fin n → X₁) (g₂ : Fin M₂' → Fin n → X₂)
      (dec' : (Fin n → Y) → Fin M₁' × Fin M₂'),
      ∀ (m₁ : Fin M₁') (m₂ : Fin M₂'),
        macMsgPairError W n M₁' M₂' g₁ g₂ dec' m₁ m₂ ≤
          macMsgPairError W n M₁ M₂ f₁ f₂ dec (Fin.castLE h1 m₁) (Fin.castLE h2 m₂) := by
  let g₁ : Fin M₁' → Fin n → X₁ := fun m => f₁ (Fin.castLE h1 m)
  let g₂ : Fin M₂' → Fin n → X₂ := fun m => f₂ (Fin.castLE h2 m)
  let dec' : (Fin n → Y) → Fin M₁' × Fin M₂' := fun y =>
    let p := dec y
    if hp : p.1.val < M₁' ∧ p.2.val < M₂' then (⟨p.1.val, hp.1⟩, ⟨p.2.val, hp.2⟩)
    else (⟨0, hM₁'⟩, ⟨0, hM₂'⟩)
  refine ⟨g₁, g₂, dec', fun m₁ m₂ => ?_⟩
  unfold macMsgPairError
  refine Finset.sum_le_sum fun y _ => ?_
  have hnn : 0 ≤ ∏ i : Fin n, W.trans (g₁ m₁ i, g₂ m₂ i) (y i) :=
    Finset.prod_nonneg fun _ _ => W.nonneg _ _
  by_cases hne : dec' y ≠ (m₁, m₂)
  · have hne_orig : dec y ≠ (Fin.castLE h1 m₁, Fin.castLE h2 m₂) := by
      intro heq
      apply hne
      simp only [dec', heq, Fin.val_castLE, m₁.isLt, m₂.isLt, and_self, ↓reduceDIte, Fin.eta]
    simp [hne, hne_orig, g₁, g₂]
  · simp [hne]
    split_ifs
    · exact le_rfl
    · exact hnn

/-- **Lemma 1(a) (Downward closure):** if `(R₁, R₂)` is achievable and `0 ≤ Rᵢ' ≤ Rᵢ`,
    then `(R₁', R₂')` is achievable. -/
theorem macMaxError_downward_closed (W : DMC (X₁ × X₂) Y) {R₁ R₂ R₁' R₂' : ℝ}
    (h : IsMacMaxErrorAchievable W R₁ R₂)
    (h₁₀ : 0 ≤ R₁') (h₂₀ : 0 ≤ R₂') (h₁ : R₁' ≤ R₁) (h₂ : R₂' ≤ R₂) :
    IsMacMaxErrorAchievable W R₁' R₂' := by
  rcases h with ⟨_, _, hach⟩
  refine ⟨h₁₀, h₂₀, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hach ε hε
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  obtain ⟨f₁, f₂, dec, herr⟩ := hN n hn
  obtain ⟨g₁, g₂, dec', hle⟩ := macMsgPairError_restrict W
    (max_one_floor_rpow_pos n R₁') (max_one_floor_rpow_pos n R₂')
    (max_one_floor_rpow_mono h₁) (max_one_floor_rpow_mono h₂) f₁ f₂ dec
  exact ⟨g₁, g₂, dec', fun m₁ m₂ => (hle m₁ m₂).trans (herr _ _)⟩

/-! ### Lemma 1(b): Concatenation, approximate time-sharing, and convexity of closure -/

/-- Concatenation of a length-`n₁` code and a length-`n₂` code with independent block decoding:
    the maximal error probability is at most the sum of the two component maximal errors. -/
lemma macMsgPairError_concat (W : DMC (X₁ × X₂) Y) {n₁ n₂ M₁ M₂ M₁' M₂' : ℕ}
    (f₁ : Fin M₁ → Fin n₁ → X₁) (f₂ : Fin M₂ → Fin n₁ → X₂)
    (d : (Fin n₁ → Y) → Fin M₁ × Fin M₂)
    (f₁' : Fin M₁' → Fin n₂ → X₁) (f₂' : Fin M₂' → Fin n₂ → X₂)
    (d' : (Fin n₂ → Y) → Fin M₁' × Fin M₂')
    {ε₁ ε₂ : ℝ}
    (he₁ : ∀ m₁ m₂, macMsgPairError W n₁ M₁ M₂ f₁ f₂ d m₁ m₂ ≤ ε₁)
    (he₂ : ∀ m₁' m₂', macMsgPairError W n₂ M₁' M₂' f₁' f₂' d' m₁' m₂' ≤ ε₂) :
    ∃ (g₁ : Fin (M₁ * M₁') → Fin (n₁ + n₂) → X₁)
      (g₂ : Fin (M₂ * M₂') → Fin (n₁ + n₂) → X₂)
      (dec : (Fin (n₁ + n₂) → Y) → Fin (M₁ * M₁') × Fin (M₂ * M₂')),
      ∀ a b, macMsgPairError W (n₁ + n₂) (M₁ * M₁') (M₂ * M₂') g₁ g₂ dec a b ≤ ε₁ + ε₂ := by
  let e₁ : Fin M₁ × Fin M₁' ≃ Fin (M₁ * M₁') := finProdFinEquiv
  let e₂ : Fin M₂ × Fin M₂' ≃ Fin (M₂ * M₂') := finProdFinEquiv
  let g₁ : Fin (M₁ * M₁') → Fin (n₁ + n₂) → X₁ := fun a =>
    Fin.append (f₁ (e₁.symm a).1) (f₁' (e₁.symm a).2)
  let g₂ : Fin (M₂ * M₂') → Fin (n₁ + n₂) → X₂ := fun b =>
    Fin.append (f₂ (e₂.symm b).1) (f₂' (e₂.symm b).2)
  let splitL (y : Fin (n₁ + n₂) → Y) : Fin n₁ → Y := fun i => y (Fin.castAdd n₂ i)
  let splitR (y : Fin (n₁ + n₂) → Y) : Fin n₂ → Y := fun j => y (Fin.natAdd n₁ j)
  let dec : (Fin (n₁ + n₂) → Y) → Fin (M₁ * M₁') × Fin (M₂ * M₂') := fun y =>
    let p := d (splitL y)
    let q := d' (splitR y)
    (e₁ (p.1, q.1), e₂ (p.2, q.2))
  refine ⟨g₁, g₂, dec, fun a b => ?_⟩
  set m₁ := (e₁.symm a).1
  set m₁' := (e₁.symm a).2
  set m₂ := (e₂.symm b).1
  set m₂' := (e₂.symm b).2
  -- Bijection `(Fin (n₁ + n₂) → Y) ≃ (Fin n₁ → Y) × (Fin n₂ → Y)`
  let splitEquiv : (Fin (n₁ + n₂) → Y) ≃ (Fin n₁ → Y) × (Fin n₂ → Y) :=
    { toFun := fun y => (splitL y, splitR y)
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun y => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [splitL, Fin.append_left]
        · simp [splitR, Fin.append_right]
      right_inv := fun ⟨y₁, y₂⟩ => by
        ext i
        · simp [splitL, Fin.append_left]
        · simp [splitR, Fin.append_right] }
  have hprod_split : ∀ y : Fin (n₁ + n₂) → Y,
      (∏ i : Fin (n₁ + n₂), W.trans (g₁ a i, g₂ b i) (y i)) =
        (∏ i : Fin n₁, W.trans (f₁ m₁ i, f₂ m₂ i) (splitL y i)) *
        (∏ j : Fin n₂, W.trans (f₁' m₁' j, f₂' m₂' j) (splitR y j)) := by
    intro y
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [g₁, g₂, splitL, m₁, m₂, Fin.append_left]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [g₁, g₂, splitR, m₁', m₂', Fin.append_right]
  -- Indicator union bound: `dec y ≠ (a, b) → d (splitL y) ≠ (m₁, m₂) ∨ d' (splitR y) ≠ (m₁', m₂')`
  have hind : ∀ y : Fin (n₁ + n₂) → Y,
      (if dec y ≠ (a, b) then (∏ i : Fin (n₁ + n₂), W.trans (g₁ a i, g₂ b i) (y i)) else 0) ≤
        (if d (splitL y) ≠ (m₁, m₂) then (∏ i : Fin n₁, W.trans (f₁ m₁ i, f₂ m₂ i) (splitL y i)) else 0) *
          (∏ j : Fin n₂, W.trans (f₁' m₁' j, f₂' m₂' j) (splitR y j)) +
        (∏ i : Fin n₁, W.trans (f₁ m₁ i, f₂ m₂ i) (splitL y i)) *
          (if d' (splitR y) ≠ (m₁', m₂') then (∏ j : Fin n₂, W.trans (f₁' m₁' j, f₂' m₂' j) (splitR y j)) else 0) := by
    intro y
    have hnn1 : 0 ≤ ∏ i : Fin n₁, W.trans (f₁ m₁ i, f₂ m₂ i) (splitL y i) :=
      Finset.prod_nonneg fun _ _ => W.nonneg _ _
    have hnn2 : 0 ≤ ∏ j : Fin n₂, W.trans (f₁' m₁' j, f₂' m₂' j) (splitR y j) :=
      Finset.prod_nonneg fun _ _ => W.nonneg _ _
    rw [hprod_split y]
    by_cases h1 : d (splitL y) = (m₁, m₂)
    · by_cases h2 : d' (splitR y) = (m₁', m₂')
      · have hdec : dec y = (a, b) := by
          simp only [dec, h1, h2, m₁, m₁', m₂, m₂', Prod.mk.eta, Equiv.apply_symm_apply]
        simp [hdec, h1, h2]
      · simp [h1, h2]
        split_ifs <;> linarith [mul_nonneg hnn1 hnn2]
    · by_cases h2 : d' (splitR y) = (m₁', m₂')
      · simp [h1, h2]
        split_ifs <;> linarith [mul_nonneg hnn1 hnn2]
      · simp [h1, h2]
        split_ifs
        · linarith [mul_nonneg hnn1 hnn2]
        · linarith [mul_nonneg hnn1 hnn2]
  calc macMsgPairError W (n₁ + n₂) (M₁ * M₁') (M₂ * M₂') g₁ g₂ dec a b
      ≤ ∑ y : Fin (n₁ + n₂) → Y,
          ((if d (splitL y) ≠ (m₁, m₂) then (∏ i : Fin n₁, W.trans (f₁ m₁ i, f₂ m₂ i) (splitL y i)) else 0) *
            (∏ j : Fin n₂, W.trans (f₁' m₁' j, f₂' m₂' j) (splitR y j)) +
          (∏ i : Fin n₁, W.trans (f₁ m₁ i, f₂ m₂ i) (splitL y i)) *
            (if d' (splitR y) ≠ (m₁', m₂') then (∏ j : Fin n₂, W.trans (f₁' m₁' j, f₂' m₂' j) (splitR y j)) else 0)) :=
        Finset.sum_le_sum fun y _ => hind y
    _ = (∑ y : Fin (n₁ + n₂) → Y,
          (if d (splitL y) ≠ (m₁, m₂) then (∏ i : Fin n₁, W.trans (f₁ m₁ i, f₂ m₂ i) (splitL y i)) else 0) *
            (∏ j : Fin n₂, W.trans (f₁' m₁' j, f₂' m₂' j) (splitR y j))) +
        (∑ y : Fin (n₁ + n₂) → Y,
          (∏ i : Fin n₁, W.trans (f₁ m₁ i, f₂ m₂ i) (splitL y i)) *
            (if d' (splitR y) ≠ (m₁', m₂') then (∏ j : Fin n₂, W.trans (f₁' m₁' j, f₂' m₂' j) (splitR y j)) else 0)) :=
        Finset.sum_add_distrib
    _ = macMsgPairError W n₁ M₁ M₂ f₁ f₂ d m₁ m₂ *
          (∑ y₂ : Fin n₂ → Y, ∏ j : Fin n₂, W.trans (f₁' m₁' j, f₂' m₂' j) (y₂ j)) +
        (∑ y₁ : Fin n₁ → Y, ∏ i : Fin n₁, W.trans (f₁ m₁ i, f₂ m₂ i) (y₁ i)) *
          macMsgPairError W n₂ M₁' M₂' f₁' f₂' d' m₁' m₂' := by
        congr 1
        · rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
          have hL : ∀ p : (Fin n₁ → Y) × (Fin n₂ → Y), splitL (splitEquiv.symm p) = p.1 :=
            fun p => funext fun i => by simp [splitEquiv, splitL, Fin.append_left]
          have hR : ∀ p : (Fin n₁ → Y) × (Fin n₂ → Y), splitR (splitEquiv.symm p) = p.2 :=
            fun p => funext fun j => by simp [splitEquiv, splitR, Fin.append_right]
          simp_rw [hL, hR, ← Finset.mul_sum, ← Finset.sum_mul]
          rfl
        · rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
          have hL : ∀ p : (Fin n₁ → Y) × (Fin n₂ → Y), splitL (splitEquiv.symm p) = p.1 :=
            fun p => funext fun i => by simp [splitEquiv, splitL, Fin.append_left]
          have hR : ∀ p : (Fin n₁ → Y) × (Fin n₂ → Y), splitR (splitEquiv.symm p) = p.2 :=
            fun p => funext fun j => by simp [splitEquiv, splitR, Fin.append_right]
          simp_rw [hL, hR, ← Finset.mul_sum, ← Finset.sum_mul]
          rfl
    _ = macMsgPairError W n₁ M₁ M₂ f₁ f₂ d m₁ m₂ +
          macMsgPairError W n₂ M₁' M₂' f₁' f₂' d' m₁' m₂' := by
        have h1 : ∑ y₁ : Fin n₁ → Y, ∏ i : Fin n₁, W.trans (f₁ m₁ i, f₂ m₂ i) (y₁ i) = 1 :=
          (W.power n₁).sum_one (fun i => (f₁ m₁ i, f₂ m₂ i))
        have h2 : ∑ y₂ : Fin n₂ → Y, ∏ j : Fin n₂, W.trans (f₁' m₁' j, f₂' m₂' j) (y₂ j) = 1 :=
          (W.power n₂).sum_one (fun j => (f₁' m₁' j, f₂' m₂' j))
        rw [h1, h2, mul_one, one_mul]
    _ ≤ ε₁ + ε₂ := add_le_add (he₁ m₁ m₂) (he₂ m₁' m₂')

/-- Helper: `2^(n R) / 2 ≤ max 1 ⌊2^(n R)⌋` for `n : ℕ` and `R ≥ 0`. -/
private lemma half_rpow_le_max_floor_local (n : ℕ) (R : ℝ) :
    (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) := by
  set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  have hfl : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
    Nat.sub_one_lt_floor _
  have hfl_le : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast le_max_right 1 _
  have h1_le : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 _
  by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2 <;> linarith

/-- **Lemma 1(b) (Approximate time-sharing):** if `p, p' ∈ C_max(W)`, `λ ∈ [0, 1]`, and `η > 0`,
    then `(max(λ p₁ + (1 - λ) p₁' - η, 0), max(λ p₂ + (1 - λ) p₂' - η, 0)) ∈ C_max(W)`. -/
theorem macMaxError_approx_timesharing (W : DMC (X₁ × X₂) Y)
    {p p' : ℝ × ℝ} (hp : IsMacMaxErrorAchievable W p.1 p.2)
    (hp' : IsMacMaxErrorAchievable W p'.1 p'.2)
    {lam η : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hη : 0 < η) :
    IsMacMaxErrorAchievable W
      (max (lam * p.1 + (1 - lam) * p'.1 - η) 0)
      (max (lam * p.2 + (1 - lam) * p'.2 - η) 0) := by
  set R₁ := max (lam * p.1 + (1 - lam) * p'.1 - η) 0
  set R₂ := max (lam * p.2 + (1 - lam) * p'.2 - η) 0
  have hR₁0 : 0 ≤ R₁ := le_max_right _ _
  have hR₂0 : 0 ≤ R₂ := le_max_right _ _
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · refine macMaxError_downward_closed W hp' hR₁0 hR₂0 ?_ ?_
    · exact max_le (by linarith) hp'.1
    · exact max_le (by linarith) hp'.2.1
  rcases eq_or_lt_of_le hlam1 with rfl | hlam_lt
  · refine macMaxError_downward_closed W hp hR₁0 hR₂0 ?_ ?_
    · exact max_le (by linarith) hp.1
    · exact max_le (by linarith) hp.2.1
  -- Interior case `0 < lam < 1`
  refine ⟨hR₁0, hR₂0, fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hp.2.2 (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hp'.2.2 (ε / 2) (half_pos hε)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (((N₁ : ℝ) + 1) / lam)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt ((N₂ : ℝ) / (1 - lam))
  obtain ⟨K₃, hK₃⟩ := exists_nat_gt ((p.1 + 2) / η)
  obtain ⟨K₄, hK₄⟩ := exists_nat_gt ((p.2 + 2) / η)
  refine ⟨max (max K₁ K₂) (max K₃ K₄), fun n hn => ?_⟩
  dsimp only
  set n₁ := Nat.floor (lam * (n : ℝ))
  have hn₁_le : n₁ ≤ n := by
    have h1 : (n₁ : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : lam * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h1.trans h2
  set n₂ := n - n₁
  have hn_eq : n₁ + n₂ = n := Nat.add_sub_of_le hn₁_le
  have hK₁n : (K₁ : ℝ) ≤ n := by exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hK₂n : (K₂ : ℝ) ≤ n := by exact_mod_cast (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hK₃n : (K₃ : ℝ) ≤ n := by exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hK₄n : (K₄ : ℝ) ≤ n := by exact_mod_cast (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hn₁_ge : N₁ ≤ n₁ := by
    have hgt : (N₁ : ℝ) + 1 < lam * (n : ℝ) := by
      have := (div_lt_iff₀ hlam_pos).mp (lt_of_lt_of_le hK₁ hK₁n)
      linarith
    have hfl : lam * (n : ℝ) - 1 < (n₁ : ℝ) := Nat.sub_one_lt_floor _
    have : (N₁ : ℝ) < (n₁ : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast this)
  have hn₂_ge : N₂ ≤ n₂ := by
    have h1m : 0 < 1 - lam := by linarith
    have hgt : (N₂ : ℝ) < (1 - lam) * (n : ℝ) := by
      have := (div_lt_iff₀ h1m).mp (lt_of_lt_of_le hK₂ hK₂n)
      linarith
    have hfl : (n₁ : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
    have hn₂_cast : (n₂ : ℝ) = (n : ℝ) - (n₁ : ℝ) := by
      rw [Nat.cast_sub hn₁_le]
    have : (N₂ : ℝ) < (n₂ : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast this)
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n₁ : ℝ) * p.1)))
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n₁ : ℝ) * p.2)))
  set M₁' := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n₂ : ℝ) * p'.1)))
  set M₂' := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n₂ : ℝ) * p'.2)))
  obtain ⟨f₁, f₂, d, hd⟩ := hN₁ n₁ hn₁_ge
  obtain ⟨f₁', f₂', d', hd'⟩ := hN₂ n₂ hn₂_ge
  obtain ⟨g₁, g₂, dec, hdec⟩ := macMsgPairError_concat W f₁ f₂ d f₁' f₂' d' hd hd'
  -- Size comparison helper for each coordinate
  have hsize : ∀ (r r' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r') (hK : (r + 2) / η < (n : ℝ)),
      Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * max (lam * r + (1 - lam) * r' - η) 0))) ≤
        Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n₁ : ℝ) * r))) *
        Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n₂ : ℝ) * r'))) := by
    intro r r' hr hr' hK
    set A := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n₁ : ℝ) * r)))
    set B := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n₂ : ℝ) * r')))
    have hAB1 : 1 ≤ A * B := Nat.mul_pos (max_one_floor_rpow_pos _ _) (max_one_floor_rpow_pos _ _)
    by_cases hpos : 0 < lam * r + (1 - lam) * r' - η
    · have hmax : max (lam * r + (1 - lam) * r' - η) 0 = lam * r + (1 - lam) * r' - η :=
        max_eq_left hpos.le
      rw [hmax]
      refine max_le hAB1 (Nat.floor_le_of_le ?_)
      have hA := half_rpow_le_max_floor_local n₁ r
      have hB := half_rpow_le_max_floor_local n₂ r'
      have hAB_real : (2 : ℝ) ^ ((n₁ : ℝ) * r + (n₂ : ℝ) * r' - 2) ≤ (A : ℝ) * (B : ℝ) := by
        have hmul := mul_le_mul hA hB (by positivity) (Nat.cast_nonneg A)
        have hpow : (2 : ℝ) ^ ((n₁ : ℝ) * r + (n₂ : ℝ) * r' - 2) =
            ((2 : ℝ) ^ ((n₁ : ℝ) * r) / 2) * ((2 : ℝ) ^ ((n₂ : ℝ) * r') / 2) := by
          rw [show (n₁ : ℝ) * r + (n₂ : ℝ) * r' - 2 =
            ((n₁ : ℝ) * r - 1) + ((n₂ : ℝ) * r' - 1) by ring,
            Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num),
            Real.rpow_sub (by norm_num), Real.rpow_one]
        linarith
      have hexp : (n : ℝ) * (lam * r + (1 - lam) * r' - η) ≤
          (n₁ : ℝ) * r + (n₂ : ℝ) * r' - 2 := by
        have hn1_lo : lam * (n : ℝ) - 1 < (n₁ : ℝ) := Nat.sub_one_lt_floor _
        have hn1_hi : (n₁ : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
        have hn2_eq : (n₂ : ℝ) = (n : ℝ) - (n₁ : ℝ) := Nat.cast_sub hn₁_le
        have hηn : r + 2 < (n : ℝ) * η := by
          have := (div_lt_iff₀ hη).mp hK; linarith
        nlinarith
      have hpow_le : (2 : ℝ) ^ ((n : ℝ) * (lam * r + (1 - lam) * r' - η)) ≤
          (2 : ℝ) ^ ((n₁ : ℝ) * r + (n₂ : ℝ) * r' - 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      exact_mod_cast hpow_le.trans hAB_real
    · push Not at hpos
      have hmax : max (lam * r + (1 - lam) * r' - η) 0 = 0 := max_eq_right hpos
      rw [hmax]
      simpa using hAB1
  have h1 := hsize p.1 p'.1 hp.1 hp'.1 (lt_of_lt_of_le hK₃ hK₃n)
  have h2 := hsize p.2 p'.2 hp.2.1 hp'.2.1 (lt_of_lt_of_le hK₄ hK₄n)
  -- Transport from `Fin (n₁ + n₂)` to `Fin n` via `hn_eq`, then restrict message sets
  obtain ⟨h₁, h₂, dec', hle⟩ := macMsgPairError_restrict W
    (max_one_floor_rpow_pos n R₁) (max_one_floor_rpow_pos n R₂)
    h1 h2 (fun m i => g₁ m (Fin.cast hn_eq.symm i))
    (fun m i => g₂ m (Fin.cast hn_eq.symm i))
    (fun y => dec (fun i => y (Fin.cast hn_eq i)))
  refine ⟨h₁, h₂, dec', fun m₁ m₂ => ?_⟩
  have hcast_err : ∀ a b,
      macMsgPairError W n (M₁ * M₁') (M₂ * M₂')
        (fun m i => g₁ m (Fin.cast hn_eq.symm i))
        (fun m i => g₂ m (Fin.cast hn_eq.symm i))
        (fun y => dec (fun i => y (Fin.cast hn_eq i))) a b =
      macMsgPairError W (n₁ + n₂) (M₁ * M₁') (M₂ * M₂') g₁ g₂ dec a b := by
    intro a b
    unfold macMsgPairError
    let eY : (Fin (n₁ + n₂) → Y) ≃ (Fin n → Y) :=
      Equiv.arrowCongr (finCongr hn_eq) (Equiv.refl Y)
    rw [← Equiv.sum_comp eY]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy_back : (fun i : Fin (n₁ + n₂) => eY y (Fin.cast hn_eq i)) = y := by
      funext i; simp [eY]
    have hcond : (dec fun i => eY y (Fin.cast hn_eq i)) = dec y := congrArg dec hy_back
    dsimp only
    by_cases h : dec y = (a, b)
    · simp [hcond, h]
    · simp only [hcond, h, ne_eq, not_false_eq_true, ↓reduceIte]
      exact (Fintype.prod_equiv (finCongr hn_eq) _ _ fun i => by simp [eY]).symm
  calc macMsgPairError W n _ _ h₁ h₂ dec' m₁ m₂
      ≤ macMsgPairError W n (M₁ * M₁') (M₂ * M₂')
          (fun m i => g₁ m (Fin.cast hn_eq.symm i))
          (fun m i => g₂ m (Fin.cast hn_eq.symm i))
          (fun y => dec (fun i => y (Fin.cast hn_eq i)))
          (Fin.castLE h1 m₁) (Fin.castLE h2 m₂) := hle m₁ m₂
    _ = macMsgPairError W (n₁ + n₂) (M₁ * M₁') (M₂ * M₂') g₁ g₂ dec
          (Fin.castLE h1 m₁) (Fin.castLE h2 m₂) := hcast_err _ _
    _ ≤ ε / 2 + ε / 2 := hdec _ _
    _ = ε := add_halves ε

/-- **Lemma 1(b) (Convexity of closure):** `closure (macMaxErrorRegion W)` is convex. -/
theorem convex_closure_macMaxErrorRegion (W : DMC (X₁ × X₂) Y) :
    Convex ℝ (closure (macMaxErrorRegion W)) := by
  intro x hx y hy a b ha hb hab
  rw [Metric.mem_closure_iff] at hx hy ⊢
  intro ε hε
  obtain ⟨p, hp, hxp⟩ := hx (ε / 3) (by positivity)
  obtain ⟨q, hq, hyq⟩ := hy (ε / 3) (by positivity)
  set η := ε / 3
  have hη : 0 < η := by positivity
  have ha1 : a ≤ 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  have hmem : (max (a * p.1 + (1 - a) * q.1 - η) 0,
      max (a * p.2 + (1 - a) * q.2 - η) 0) ∈ macMaxErrorRegion W :=
    macMaxError_approx_timesharing W hp hq ha ha1 hη
  refine ⟨_, hmem, ?_⟩
  rw [Prod.dist_eq]
  have hcoord : ∀ (u v pu qv : ℝ), 0 ≤ pu → 0 ≤ qv →
      dist u pu < ε / 3 → dist v qv < ε / 3 →
      dist (a * u + (1 - a) * v) (max (a * pu + (1 - a) * qv - η) 0) < ε := by
    intro u v pu qv hpu hqv hdu hdv
    rw [Real.dist_eq] at hdu hdv ⊢
    have hlin : |a * u + (1 - a) * v - (a * pu + (1 - a) * qv)| < ε / 3 := by
      have heq : a * u + (1 - a) * v - (a * pu + (1 - a) * qv) =
          a * (u - pu) + (1 - a) * (v - qv) := by ring
      rw [heq]
      calc |a * (u - pu) + (1 - a) * (v - qv)|
          ≤ |a * (u - pu)| + |(1 - a) * (v - qv)| := abs_add_le _ _
        _ = a * |u - pu| + (1 - a) * |v - qv| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (show 0 ≤ 1 - a by linarith)]
        _ < a * (ε / 3) + (1 - a) * (ε / 3) := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · linarith
            · have h1 : a * |u - pu| < a * (ε / 3) := mul_lt_mul_of_pos_left hdu ha_pos
              have h2 : (1 - a) * |v - qv| ≤ (1 - a) * (ε / 3) :=
                mul_le_mul_of_nonneg_left hdv.le (by linarith)
              linarith
        _ = ε / 3 := by ring
    have hconv_nn : 0 ≤ a * pu + (1 - a) * qv := add_nonneg (mul_nonneg ha hpu) (mul_nonneg (by linarith) hqv)
    have hshift : |a * pu + (1 - a) * qv - max (a * pu + (1 - a) * qv - η) 0| ≤ η := by
      rw [abs_le]
      constructor
      · have : max (a * pu + (1 - a) * qv - η) 0 ≤ a * pu + (1 - a) * qv :=
          max_le (by linarith) hconv_nn
        linarith
      · have : a * pu + (1 - a) * qv - η ≤ max (a * pu + (1 - a) * qv - η) 0 := le_max_left _ _
        linarith
    have htri := abs_add_le (a * u + (1 - a) * v - (a * pu + (1 - a) * qv))
      (a * pu + (1 - a) * qv - max (a * pu + (1 - a) * qv - η) 0)
    have hsum : (a * u + (1 - a) * v - (a * pu + (1 - a) * qv)) +
        (a * pu + (1 - a) * qv - max (a * pu + (1 - a) * qv - η) 0) =
        a * u + (1 - a) * v - max (a * pu + (1 - a) * qv - η) 0 := by ring
    rw [hsum] at htri
    dsimp only [η] at hshift
    linarith
  rw [Prod.dist_eq] at hxp hyq
  have h1 : dist (a * x.1 + b * y.1) (max (a * p.1 + (1 - a) * q.1 - η) 0) < ε := by
    rw [hb_eq]
    exact hcoord x.1 y.1 p.1 q.1 hp.1 hq.1 (lt_of_le_of_lt (le_max_left _ _) hxp)
      (lt_of_le_of_lt (le_max_left _ _) hyq)
  have h2 : dist (a * x.2 + b * y.2) (max (a * p.2 + (1 - a) * q.2 - η) 0) < ε := by
    rw [hb_eq]
    exact hcoord x.2 y.2 p.2 q.2 hp.2.1 hq.2.1 (lt_of_le_of_lt (le_max_right _ _) hxp)
      (lt_of_le_of_lt (le_max_right _ _) hyq)
  exact max_lt h1 h2

/-! ### Lemma 1(c): Ray-closure invariance -/

/-- **Lemma 1(c) (Ray-closure invariance):** for any nonzero nonnegative direction `(α, β)`,
    `C_{max,ray}(W, α, β) = sup { t ≥ 0 | (t α, t β) ∈ cl C_max(W) }`. -/
theorem macMaxErrorRayCapacity_closure [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : DMC (X₁ × X₂) Y) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) :
    macMaxErrorRayCapacity W α β =
      sSup { t : ℝ | 0 ≤ t ∧ (t * α, t * β) ∈ closure (macMaxErrorRegion W) } := by
  set S₁ := { t : ℝ | 0 ≤ t ∧ IsMacMaxErrorAchievable W (t * α) (t * β) }
  set S₂ := { t : ℝ | 0 ≤ t ∧ (t * α, t * β) ∈ closure (macMaxErrorRegion W) }
  have h0 : (0 : ℝ) ∈ S₁ := by
    refine ⟨le_rfl, ?_⟩
    simpa using InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.isMacMaxErrorAchievable_zero W
  have hS₁_sub : S₁ ⊆ S₂ := fun t ht => ⟨ht.1, subset_closure ht.2⟩
  have hS₂_bdd : BddAbove S₂ := by
    refine ⟨(Real.logb 2 (Fintype.card X₁ : ℝ) + Real.logb 2 (Fintype.card X₂ : ℝ)) / (α + β), ?_⟩
    rintro t ⟨_, ht⟩
    rw [Metric.mem_closure_iff] at ht
    by_contra hgt
    push Not at hgt
    set δ := (t * (α + β) - (Real.logb 2 (Fintype.card X₁ : ℝ) + Real.logb 2 (Fintype.card X₂ : ℝ))) / 3
    have hδ : 0 < δ := by
      have := (div_lt_iff₀ hsum).mp hgt
      dsimp only [δ]
      linarith
    obtain ⟨p, hp, hdist⟩ := ht δ hδ
    have hc := InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxError_le_log_card W hp
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
    have h1 := (abs_lt.mp hdist.1).2
    have h2 := (abs_lt.mp hdist.2).2
    have hgt' : Real.logb 2 (Fintype.card X₁ : ℝ) + Real.logb 2 (Fintype.card X₂ : ℝ) < t * (α + β) :=
      (div_lt_iff₀ hsum).mp hgt
    dsimp only [δ] at h1 h2
    linarith [hc.1, hc.2.1]
  have hS₁_bdd : BddAbove S₁ := hS₂_bdd.mono hS₁_sub
  unfold macMaxErrorRayCapacity
  change sSup S₁ = sSup S₂
  refine le_antisymm (csSup_le_csSup hS₂_bdd ⟨0, h0⟩ hS₁_sub) ?_
  refine csSup_le ⟨0, hS₁_sub h0⟩ ?_
  rintro t' ⟨ht'0, ht'⟩
  -- For every `0 ≤ t < t'`, show `t ∈ S₁`, hence `t ≤ sSup S₁`.
  by_contra hgt
  push Not at hgt
  set t := (sSup S₁ + t') / 2
  have hsSup_nn : 0 ≤ sSup S₁ := le_csSup hS₁_bdd h0
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have htt' : t < t' := by dsimp only [t]; linarith
  have hts : sSup S₁ < t := by dsimp only [t]; linarith
  -- Choose `ε > 0` small enough that `p ∈ C_max` within `ε` of `(t' α, t' β)` dominates `(t α, t β)`
  have hmin_pos : 0 < (t' - t) * (if α > 0 ∧ β > 0 then min α β else max α β) := by
    apply mul_pos (by linarith)
    split_ifs with h
    · exact lt_min h.1 h.2
    · rcases eq_or_lt_of_le hα with rfl | ha
      · exact lt_of_lt_of_le (by linarith) (le_max_right (0 : ℝ) β)
      · exact lt_of_lt_of_le ha (le_max_left α β)
  set ε := (t' - t) * (if α > 0 ∧ β > 0 then min α β else max α β)
  rw [Metric.mem_closure_iff] at ht'
  obtain ⟨p, hp, hdist⟩ := ht' ε hmin_pos
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  have htα : t * α ≤ p.1 := by
    rcases eq_or_lt_of_le hα with rfl | ha
    · simpa using hp.1
    · have hε_le : ε ≤ (t' - t) * α := by
        dsimp only [ε]
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
        · have hb0 : β = 0 := by
            rcases eq_or_lt_of_le hβ with hb | hb
            · exact hb.symm
            · exact absurd ⟨ha, hb⟩ h
          rw [hb0, max_eq_left ha.le]
      have := (abs_lt.mp hdist.1).2
      linarith
  have htβ : t * β ≤ p.2 := by
    rcases eq_or_lt_of_le hβ with rfl | hb
    · simpa using hp.2.1
    · have hε_le : ε ≤ (t' - t) * β := by
        dsimp only [ε]
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        · have ha0 : α = 0 := by
            rcases eq_or_lt_of_le hα with ha | ha
            · exact ha.symm
            · exact absurd ⟨ha, hb⟩ h
          rw [ha0, max_eq_right hb.le]
      have := (abs_lt.mp hdist.2).2
      linarith
  have ht_mem : t ∈ S₁ :=
    ⟨ht0, macMaxError_downward_closed W hp (mul_nonneg ht0 hα) (mul_nonneg ht0 hβ) htα htβ⟩
  have hle : t ≤ sSup S₁ := le_csSup hS₁_bdd ht_mem
  linarith

/-! ### Lemma 1(d): Deterministic channels force zero error when `e_max < 1` -/

/-- **Lemma 1(d) (Deterministic channels):** if `W(y | x₁, x₂) ∈ {0, 1}` for all `(x₁, x₂, y)`,
    then any deterministic block code with message-pair error `< 1` has message-pair error `= 0`. -/
theorem macMaxError_det_zero_error (W : DMC (X₁ × X₂) Y)
    (hdet : ∀ x y, W.trans x y = 0 ∨ W.trans x y = 1)
    {n M₁ M₂ : ℕ}
    (f₁ : Fin M₁ → Fin n → X₁) (f₂ : Fin M₂ → Fin n → X₂)
    (dec : (Fin n → Y) → Fin M₁ × Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂)
    (hlt : macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂ < 1) :
    macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂ = 0 := by
  have hprod01 : ∀ y : Fin n → Y,
      (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i)) = 0 ∨
      (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i)) = 1 := by
    intro y
    by_cases h0 : ∃ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i) = 0
    · left
      obtain ⟨i, hi⟩ := h0
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    · right
      push Not at h0
      exact Finset.prod_eq_one fun i _ => (hdet _ _).resolve_left (h0 i)
  unfold macMsgPairError at hlt ⊢
  refine Finset.sum_eq_zero fun y _ => ?_
  split_ifs with hy
  · rcases hprod01 y with h0 | h1
    · exact h0
    · exfalso
      have hle : (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i)) ≤
          ∑ y' : Fin n → Y,
            if dec y' ≠ (m₁, m₂) then (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y' i)) else 0 := by
        have := Finset.single_le_sum
          (f := fun y' : Fin n → Y =>
            if dec y' ≠ (m₁, m₂) then (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y' i)) else 0)
          (fun y' _ => by
            split_ifs
            · exact Finset.prod_nonneg fun _ _ => W.nonneg _ _
            · exact le_rfl)
          (Finset.mem_univ y)
        simpa [hy] using this
      linarith
  · rfl

/-! ### Link to average-error operational capacity region -/

/-- Every maximal-error achievable rate pair is average-error achievable. -/
theorem isMACAchievable_of_isMacMaxErrorAchievable (W : DMC (X₁ × X₂) Y) {R₁ R₂ : ℝ}
    (h : IsMacMaxErrorAchievable W R₁ R₂) : IsMACAchievable W R₁ R₂ := by
  rcases h with ⟨hR₁, hR₂, hach⟩
  refine ⟨hR₁, hR₂, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := hach δ hδ
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  obtain ⟨f₁, f₂, dec, herr⟩ := hN n hn
  refine ⟨f₁, f₂, dec, ?_⟩
  set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  set M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  have hM₁ : M₁ ≠ 0 := (max_one_floor_rpow_pos n R₁).ne'
  have hM₂ : M₂ ≠ 0 := (max_one_floor_rpow_pos n R₂).ne'
  unfold macAvgError
  have hne_or : ¬ (M₁ = 0 ∨ M₂ = 0) := by push Not; exact ⟨hM₁, hM₂⟩
  split_ifs with hor
  · exact (hne_or hor).elim
  · have hsum : ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y,
        (if dec y ≠ (m₁, m₂) then (W.power n).trans (fun i => (f₁ m₁ i, f₂ m₂ i)) y else 0) ≤
        ((M₁ * M₂ : ℕ) : ℝ) * δ := by
      calc ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y,
            (if dec y ≠ (m₁, m₂) then (W.power n).trans (fun i => (f₁ m₁ i, f₂ m₂ i)) y else 0)
          ≤ ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, δ :=
            Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => herr m₁ m₂
        _ = ((M₁ * M₂ : ℕ) : ℝ) * δ := by simp [Nat.cast_mul]; ring
    have hpos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (max_one_floor_rpow_pos n R₁) (max_one_floor_rpow_pos n R₂)
    calc (1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) * _
        ≤ (1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) * (((M₁ * M₂ : ℕ) : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = δ := by field_simp [hpos.ne']

/-- The closure of the maximal-error capacity region is contained in the average-error
    operational capacity region `macOperationalRegion W`. -/
theorem closure_macMaxErrorRegion_subset_macOperationalRegion (W : DMC (X₁ × X₂) Y) :
    closure (macMaxErrorRegion W) ⊆ macOperationalRegion W :=
  closure_mono fun _ h => isMACAchievable_of_isMacMaxErrorAchievable W h

end InfoTheory.PaperProofs.MacMaxErrorSwitching
