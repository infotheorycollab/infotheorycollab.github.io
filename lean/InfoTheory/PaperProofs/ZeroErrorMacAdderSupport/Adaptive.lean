import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Sort

/-!
# Adaptive Interval Splitting and Composable Path-Allowance Codes

Formalizes:
- **Lemma 1** (`sigma_injective`, `group_collision_law`): group-level mask invariance and
  exact score shift under the constant-drop hypothesis.
- **Definition 2** (`Box`, `canonicalPath`, `BoxTree`): `t`-separated box trees and their
  canonical monotone unit-step paths.
- **Theorem 1** (`adaptive_box_tree_pa`): adaptive box-tree splitting generates a
  `PathAllowanceCode` of blocklength `n * (m * d)` and score range `T`.
- **Proposition 1** (`pa_lift`, `pa_lift_card_P`, `pa_lift_card_B`): composable `J`-copy
  path-allowance lift and exact polynomial-power cardinality formulas.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroErrorMacAdder

open InfoTheory

/-! ### Part 1: Lemma 1 (Group-Level Mask Invariance and Exact Score Shift) -/

/-- Complement-closed core `C₀ = A₀ ∩ Ā₀`. -/
def coreCode {d : ℕ} (A0 : Finset (Fin d → Fin 2)) : Finset (Fin d → Fin 2) :=
  A0 ∩ codeCompl A0

/-- Exceptional set `E₀ = A₀ \ C₀`. -/
def exceptCode {d : ℕ} (A0 : Finset (Fin d → Fin 2)) : Finset (Fin d → Fin 2) :=
  A0 \ coreCode A0

theorem mem_exceptCode {d : ℕ} {A0 : Finset (Fin d → Fin 2)} {x : Fin d → Fin 2} :
    x ∈ exceptCode A0 ↔ x ∈ A0 ∧ bitCompl x ∉ A0 := by
  simp [exceptCode, coreCode, mem_codeCompl]

theorem bitCompl_not_mem_of_mem_exceptCode {d : ℕ} {A0 : Finset (Fin d → Fin 2)}
    {x : Fin d → Fin 2} (hx : x ∈ exceptCode A0) : bitCompl x ∉ A0 :=
  (mem_exceptCode.mp hx).2

theorem mem_coreCode_of_mem_not_exceptCode {d : ℕ} {A0 : Finset (Fin d → Fin 2)}
    {x : Fin d → Fin 2} (hx : x ∈ A0) (hne : x ∉ exceptCode A0) : x ∈ coreCode A0 := by
  by_contra hc
  exact hne (Finset.mem_sdiff.mpr ⟨hx, hc⟩)

theorem mem_codeCompl_of_mem_coreCode {d : ℕ} {A0 : Finset (Fin d → Fin 2)}
    {x : Fin d → Fin 2} (hx : x ∈ coreCode A0) : x ∈ codeCompl A0 :=
  (Finset.mem_inter.mp hx).2

/-- The `E₀`-mask `M(u) = {r | u r ∈ E₀}` of a base word `u ∈ A₀^m`. -/
def maskE0 {d m : ℕ} (A0 : Finset (Fin d → Fin 2)) (u : Fin m → Fin d → Fin 2) :
    Finset (Fin m) :=
  Finset.univ.filter (fun r => u r ∈ exceptCode A0)

/-- 0-indexed rank of `r` among elements of a finset `M ⊆ Fin m`. -/
def rankIn {m : ℕ} (M : Finset (Fin m)) (r : Fin m) : ℕ :=
  (M.filter (· < r)).card

/-- Group-level switch map `σ(u, x)`: complements `u r` at the first `x` coordinates of `M(u)`. -/
def sigma {d m : ℕ} (A0 : Finset (Fin d → Fin 2)) (u : Fin m → Fin d → Fin 2) (x : ℕ) :
    Fin m → Fin d → Fin 2 :=
  fun r => if u r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u) r < x then bitCompl (u r) else u r

/-- Additive extension of score `S` to `B₀^m`. -/
def scoreSum {d m : ℕ} (S : (Fin d → Fin 2) → ℤ) (y : Fin m → Fin d → Fin 2) : ℤ :=
  ∑ r : Fin m, S (y r)

/-- Constant-drop hypothesis (eq. `const-drop`) for a seed `(A₀, B₀)` with score `S` and drop `g`. -/
def HasConstDrop {d : ℕ} (A0 B0 : Finset (Fin d → Fin 2))
    (S : (Fin d → Fin 2) → ℤ) (g : ℕ) : Prop :=
  ∀ e ∈ exceptCode A0, ∀ e' ∈ exceptCode A0, ∀ b ∈ B0, ∀ b' ∈ B0,
    (∀ i : Fin d, (e i).1 + (b i).1 = (bitCompl e' i).1 + (b' i).1) →
    S b - S b' = (g : ℤ)

private theorem rankIn_orderEmbOfFin {m : ℕ} (M : Finset (Fin m)) (k : Fin M.card) :
    rankIn M (M.orderEmbOfFin rfl k) = k.val := by
  unfold rankIn
  have hEq : M.filter (· < M.orderEmbOfFin rfl k) =
      (Finset.univ.filter (fun j : Fin M.card => j < k)).image (M.orderEmbOfFin rfl) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, hlt⟩
      have hmem : r ∈ Set.range (M.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hr
      obtain ⟨j, rfl⟩ := hmem
      exact ⟨j, (M.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hjk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem M rfl j, (M.orderEmbOfFin rfl).lt_iff_lt.mpr hjk⟩
  rw [hEq, Finset.card_image_of_injective _ (M.orderEmbOfFin rfl).injective]
  have hcard : (Finset.univ.filter (fun j : Fin M.card => j < k)).card = k.val := by
    have h1 : Finset.univ.filter (fun j : Fin M.card => j < k) = Finset.Iio k := by
      ext j; simp
    rw [h1, Fin.card_Iio]
  exact hcard

theorem card_filter_rankIn_lt {m : ℕ} (M : Finset (Fin m)) {x : ℕ} (hx : x ≤ M.card) :
    (M.filter (fun r => rankIn M r < x)).card = x := by
  have hEq : M.filter (fun r => rankIn M r < x) =
      (Finset.univ.filter (fun k : Fin M.card => k.val < x)).image (M.orderEmbOfFin rfl) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, hlt⟩
      have hmem : r ∈ Set.range (M.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hr
      obtain ⟨k, rfl⟩ := hmem
      rw [rankIn_orderEmbOfFin] at hlt
      exact ⟨k, hlt, rfl⟩
    · rintro ⟨k, hkx, rfl⟩
      refine ⟨Finset.orderEmbOfFin_mem M rfl k, ?_⟩
      rwa [rankIn_orderEmbOfFin]
  rw [hEq, Finset.card_image_of_injective _ (M.orderEmbOfFin rfl).injective]
  have hInj : Function.Injective (fun j : Fin x => (⟨j.val, lt_of_lt_of_le j.isLt hx⟩ : Fin M.card)) := by
    intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)
  have hImg : Finset.univ.filter (fun k : Fin M.card => k.val < x) =
      Finset.univ.image (fun j : Fin x => (⟨j.val, lt_of_lt_of_le j.isLt hx⟩ : Fin M.card)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hk; exact ⟨⟨k.val, hk⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  rw [hImg, Finset.card_image_of_injective _ hInj, Finset.card_fin]

private theorem card_filter_rankIn_Ico {m : ℕ} (M : Finset (Fin m)) {x x' : ℕ}
    (hxx' : x ≤ x') (hx' : x' ≤ M.card) :
    (M.filter (fun r => x ≤ rankIn M r ∧ rankIn M r < x')).card = x' - x := by
  have hdisj : Disjoint (M.filter (fun r => rankIn M r < x))
      (M.filter (fun r => x ≤ rankIn M r ∧ rankIn M r < x')) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hunion : M.filter (fun r => rankIn M r < x) ∪
      M.filter (fun r => x ≤ rankIn M r ∧ rankIn M r < x') =
      M.filter (fun r => rankIn M r < x') := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hr, h⟩ | ⟨hr, _, h⟩)
      · exact ⟨hr, lt_of_lt_of_le h hxx'⟩
      · exact ⟨hr, h⟩
    · rintro ⟨hr, h⟩
      by_cases hlt : rankIn M r < x
      · exact Or.inl ⟨hr, hlt⟩
      · exact Or.inr ⟨hr, Nat.le_of_not_lt hlt, h⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_filter_rankIn_lt M (le_trans hxx' hx'), card_filter_rankIn_lt M hx'] at hcard
  omega

/-- Lemma 1 (part 1): `(u, x) ↦ σ(u, x)` is injective on `{(u, x) | u ∈ A₀^m, 0 ≤ x ≤ |M(u)|}`. -/
theorem sigma_injective {d m : ℕ} (A0 : Finset (Fin d → Fin 2))
    {u u' : Fin m → Fin d → Fin 2} {x x' : ℕ}
    (hu : ∀ r, u r ∈ A0) (hu' : ∀ r, u' r ∈ A0)
    (hx : x ≤ (maskE0 A0 u).card) (hx' : x' ≤ (maskE0 A0 u').card)
    (heq : sigma A0 u x = sigma A0 u' x') : u = u' ∧ x = x' := by
  have hmem : ∀ r, (u r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u) r < x) ↔
      (u' r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u') r < x') := by
    intro r
    have hnotA : ∀ (v : Fin m → Fin d → Fin 2) (k : ℕ), (∀ s, v s ∈ A0) →
        (sigma A0 v k r ∉ A0 ↔ v r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 v) r < k) := by
      intro v k hv
      unfold sigma
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => bitCompl_not_mem_of_mem_exceptCode h.1⟩
      · exact ⟨fun hna => absurd (hv r) hna, fun hc => absurd hc h⟩
    rw [← hnotA u x hu, ← hnotA u' x' hu', heq]
  have hu_eq : u = u' := by
    funext r
    have hr := congrFun heq r
    unfold sigma at hr
    by_cases h : u r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u) r < x
    · have h' := (hmem r).mp h
      rw [if_pos h, if_pos h'] at hr
      exact bitCompl_injective d hr
    · have h' : ¬ (u' r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u') r < x') :=
        fun hc => h ((hmem r).mpr hc)
      rw [if_neg h, if_neg h'] at hr
      exact hr
  subst hu_eq
  refine ⟨rfl, ?_⟩
  have hfilt : (maskE0 A0 u).filter (fun r => rankIn (maskE0 A0 u) r < x) =
      (maskE0 A0 u).filter (fun r => rankIn (maskE0 A0 u) r < x') := by
    ext r
    simp only [Finset.mem_filter]
    have hmr : r ∈ maskE0 A0 u ↔ u r ∈ exceptCode A0 := by simp [maskE0]
    rw [hmr]
    exact hmem r
  have hcard := congrArg Finset.card hfilt
  rw [card_filter_rankIn_lt _ hx, card_filter_rankIn_lt _ hx'] at hcard
  exact hcard

/-- Lemma 1 (Group-Level Mask Invariance and Exact Score Shift). -/
theorem group_collision_law {d m : ℕ} {A0 B0 : Finset (Fin d → Fin 2)}
    {S : (Fin d → Fin 2) → ℤ} {g : ℕ}
    (hUD : IsAdderMACCode d A0 B0) (hDrop : HasConstDrop A0 B0 S g)
    {u u' : Fin m → Fin d → Fin 2} {x x' : ℕ}
    {y y' : Fin m → Fin d → Fin 2}
    (hu : ∀ r, u r ∈ A0) (hu' : ∀ r, u' r ∈ A0)
    (hx : x ≤ (maskE0 A0 u).card) (hx' : x' ≤ (maskE0 A0 u').card)
    (hy : ∀ r, y r ∈ B0) (hy' : ∀ r, y' r ∈ B0)
    (hcoll : ∀ r : Fin m, ∀ i : Fin d,
      (sigma A0 u x r i).1 + (y r i).1 = (sigma A0 u' x' r i).1 + (y' r i).1) :
    maskE0 A0 u = maskE0 A0 u' ∧
    scoreSum S y - scoreSum S y' = (g : ℤ) * ((x' : ℤ) - (x : ℤ)) ∧
    (x = x' → u = u' ∧ y = y') := by
  have hUDc : IsAdderMACCode d (codeCompl A0) B0 := isAdderMACCode_compl_left hUD
  -- Step 1: mask invariance M(u) = M(u')
  have hMask : maskE0 A0 u = maskE0 A0 u' := by
    ext r
    simp only [maskE0, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro hr
    · by_contra hr'
      have hc' : u' r ∈ coreCode A0 := mem_coreCode_of_mem_not_exceptCode (hu' r) hr'
      have hsig' : sigma A0 u' x' r = u' r := by
        unfold sigma; rw [if_neg (fun h => hr' h.1)]
      by_cases hsw : u r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u) r < x
      · have h1 : bitCompl (u r) ∈ codeCompl A0 := by rw [mem_codeCompl, bitCompl_bitCompl]; exact hu r
        have h2 : u' r ∈ codeCompl A0 := mem_codeCompl_of_mem_coreCode hc'
        have hcolr : ∀ i, (bitCompl (u r) i).1 + (y r i).1 = (u' r i).1 + (y' r i).1 := by
          intro i; have := hcoll r i; rw [hsig'] at this; unfold sigma at this; rw [if_pos hsw] at this; exact this
        have hEq := (hUDc _ h1 _ h2 _ (hy r) _ (hy' r) hcolr).1
        exact bitCompl_not_mem_of_mem_exceptCode hr (hEq ▸ hu' r)
      · have hcolr : ∀ i, (u r i).1 + (y r i).1 = (u' r i).1 + (y' r i).1 := by
          intro i; have := hcoll r i; rw [hsig'] at this; unfold sigma at this; rw [if_neg hsw] at this; exact this
        have hEq := (hUD _ (hu r) _ (hu' r) _ (hy r) _ (hy' r) hcolr).1
        exact hr' (hEq ▸ hr)
    · by_contra hr'
      have hc' : u r ∈ coreCode A0 := mem_coreCode_of_mem_not_exceptCode (hu r) hr'
      have hsig : sigma A0 u x r = u r := by
        unfold sigma; rw [if_neg (fun h => hr' h.1)]
      by_cases hsw' : u' r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u') r < x'
      · have h1 : u r ∈ codeCompl A0 := mem_codeCompl_of_mem_coreCode hc'
        have h2 : bitCompl (u' r) ∈ codeCompl A0 := by
          rw [mem_codeCompl, bitCompl_bitCompl]; exact hu' r
        have hcolr : ∀ i, (u r i).1 + (y r i).1 = (bitCompl (u' r) i).1 + (y' r i).1 := by
          intro i; have := hcoll r i; rw [hsig] at this; unfold sigma at this; rw [if_pos hsw'] at this; exact this
        have hEq := (hUDc _ h1 _ h2 _ (hy r) _ (hy' r) hcolr).1
        exact bitCompl_not_mem_of_mem_exceptCode hr (hEq ▸ hu r)
      · have hcolr : ∀ i, (u r i).1 + (y r i).1 = (u' r i).1 + (y' r i).1 := by
          intro i; have := hcoll r i; rw [hsig] at this; unfold sigma at this; rw [if_neg hsw'] at this; exact this
        have hEq := (hUD _ (hu r) _ (hu' r) _ (hy r) _ (hy' r) hcolr).1
        exact hr' (hEq.symm ▸ hr)
  -- Helper: coordinates where both are unswitched or both switched give u r = u' r ∧ y r = y' r
  have hSame : ∀ r : Fin m,
      ((r ∉ maskE0 A0 u) ∨
       (r ∈ maskE0 A0 u ∧ rankIn (maskE0 A0 u) r < min x x') ∨
       (r ∈ maskE0 A0 u ∧ max x x' ≤ rankIn (maskE0 A0 u) r)) →
      u r = u' r ∧ y r = y' r := by
    intro r hcase
    have hmr : r ∈ maskE0 A0 u ↔ u r ∈ exceptCode A0 := by simp [maskE0]
    have hmr' : r ∈ maskE0 A0 u ↔ u' r ∈ exceptCode A0 := by rw [hMask]; simp [maskE0]
    rcases hcase with hnot | ⟨hmem, hlt⟩ | ⟨hmem, hge⟩
    · have hne : u r ∉ exceptCode A0 := fun h => hnot (hmr.mpr h)
      have hne' : u' r ∉ exceptCode A0 := fun h => hnot (hmr'.mpr h)
      have hcolr : ∀ i, (u r i).1 + (y r i).1 = (u' r i).1 + (y' r i).1 := by
        intro i; have := hcoll r i; unfold sigma at this
        rw [if_neg (fun h => hne h.1), if_neg (fun h => hne' h.1)] at this; exact this
      exact hUD _ (hu r) _ (hu' r) _ (hy r) _ (hy' r) hcolr
    · have hsw : u r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u) r < x :=
        ⟨hmr.mp hmem, lt_of_lt_of_le hlt (min_le_left _ _)⟩
      have hsw' : u' r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u') r < x' :=
        ⟨hmr'.mp hmem, by rw [← hMask]; exact lt_of_lt_of_le hlt (min_le_right _ _)⟩
      have hcolr : ∀ i, (bitCompl (u r) i).1 + (y r i).1 = (bitCompl (u' r) i).1 + (y' r i).1 := by
        intro i; have := hcoll r i; unfold sigma at this
        rw [if_pos hsw, if_pos hsw'] at this; exact this
      have h1 : bitCompl (u r) ∈ codeCompl A0 := by rw [mem_codeCompl, bitCompl_bitCompl]; exact hu r
      have h2 : bitCompl (u' r) ∈ codeCompl A0 := by rw [mem_codeCompl, bitCompl_bitCompl]; exact hu' r
      obtain ⟨ha, hb⟩ := hUDc _ h1 _ h2 _ (hy r) _ (hy' r) hcolr
      exact ⟨bitCompl_injective d ha, hb⟩
    · have hns : ¬ (u r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u) r < x) := by
        intro ⟨_, hlt⟩; exact not_lt.mpr (le_trans (le_max_left _ _) hge) hlt
      have hns' : ¬ (u' r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u') r < x') := by
        intro ⟨_, hlt⟩; rw [← hMask] at hlt
        exact not_lt.mpr (le_trans (le_max_right _ _) hge) hlt
      have hcolr : ∀ i, (u r i).1 + (y r i).1 = (u' r i).1 + (y' r i).1 := by
        intro i; have := hcoll r i; unfold sigma at this
        rw [if_neg hns, if_neg hns'] at this; exact this
      exact hUD _ (hu r) _ (hu' r) _ (hy r) _ (hy' r) hcolr
  -- Step 3: x = x' → u = u' ∧ y = y'
  have hEqOfX : x = x' → u = u' ∧ y = y' := by
    intro hxx
    subst hxx
    have hall : ∀ r, u r = u' r ∧ y r = y' r := by
      intro r
      apply hSame r
      by_cases hm : r ∈ maskE0 A0 u
      · by_cases hlt : rankIn (maskE0 A0 u) r < x
        · exact Or.inr (Or.inl ⟨hm, by simpa using hlt⟩)
        · exact Or.inr (Or.inr ⟨hm, by simpa using Nat.le_of_not_lt hlt⟩)
      · exact Or.inl hm
    exact ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
  -- Step 2: score shift S(y) - S(y') = g * (x' - x)
  have hScoreLe : ∀ (u₁ u₂ y₁ y₂ : Fin m → Fin d → Fin 2) (x₁ x₂ : ℕ),
      (∀ r, u₁ r ∈ A0) → (∀ r, u₂ r ∈ A0) →
      x₁ ≤ x₂ → x₂ ≤ (maskE0 A0 u₁).card →
      maskE0 A0 u₁ = maskE0 A0 u₂ →
      (∀ r, y₁ r ∈ B0) → (∀ r, y₂ r ∈ B0) →
      (∀ r i, (sigma A0 u₁ x₁ r i).1 + (y₁ r i).1 = (sigma A0 u₂ x₂ r i).1 + (y₂ r i).1) →
      (∀ r, ((r ∉ maskE0 A0 u₁) ∨
             (r ∈ maskE0 A0 u₁ ∧ rankIn (maskE0 A0 u₁) r < min x₁ x₂) ∨
             (r ∈ maskE0 A0 u₁ ∧ max x₁ x₂ ≤ rankIn (maskE0 A0 u₁) r)) → y₁ r = y₂ r) →
      scoreSum S y₁ - scoreSum S y₂ = (g : ℤ) * ((x₂ : ℤ) - (x₁ : ℤ)) := by
    intro u₁ u₂ y₁ y₂ x₁ x₂ _ _ hle hx₂ hM hy₁ hy₂ hcol hS_eq
    unfold scoreSum
    rw [← Finset.sum_sub_distrib]
    set M := maskE0 A0 u₁
    set D := M.filter (fun r => x₁ ≤ rankIn M r ∧ rankIn M r < x₂)
    have hterm : ∀ r : Fin m, S (y₁ r) - S (y₂ r) = if r ∈ D then (g : ℤ) else 0 := by
      intro r
      by_cases hrD : r ∈ D
      · rw [if_pos hrD]
        simp only [D, Finset.mem_filter] at hrD
        obtain ⟨hm, hge, hlt⟩ := hrD
        have he₁ : u₁ r ∈ exceptCode A0 := by simpa [M, maskE0] using hm
        have he₂ : u₂ r ∈ exceptCode A0 := by
          have : r ∈ maskE0 A0 u₂ := hM ▸ hm
          simpa [maskE0] using this
        have hns₁ : ¬ (u₁ r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u₁) r < x₁) := by
          intro ⟨_, h⟩; dsimp only [M] at hge; omega
        have hsw₂ : u₂ r ∈ exceptCode A0 ∧ rankIn (maskE0 A0 u₂) r < x₂ :=
          ⟨he₂, by rw [← hM]; exact hlt⟩
        have hcolr : ∀ i, (u₁ r i).1 + (y₁ r i).1 = (bitCompl (u₂ r) i).1 + (y₂ r i).1 := by
          intro i; have := hcol r i; unfold sigma at this
          rw [if_neg hns₁, if_pos hsw₂] at this; exact this
        exact hDrop (u₁ r) he₁ (u₂ r) he₂ (y₁ r) (hy₁ r) (y₂ r) (hy₂ r) hcolr
      · rw [if_neg hrD]
        have hy_eq : y₁ r = y₂ r := by
          apply hS_eq r
          by_cases hm : r ∈ M
          · simp only [D, Finset.mem_filter] at hrD
            push_neg at hrD
            by_cases hlt : rankIn M r < x₁
            · exact Or.inr (Or.inl ⟨hm, by rw [min_eq_left hle]; exact hlt⟩)
            · have hge := hrD hm (Nat.le_of_not_lt hlt)
              exact Or.inr (Or.inr ⟨hm, by rw [max_eq_right hle]; exact hge⟩)
          · exact Or.inl hm
        rw [hy_eq, sub_self]
    rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hfilt : Finset.univ.filter (· ∈ D) = D := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilt, card_filter_rankIn_Ico M hle hx₂]
    have hsub : ((x₂ - x₁ : ℕ) : ℤ) = (x₂ : ℤ) - (x₁ : ℤ) := Nat.cast_sub hle
    rw [hsub, mul_comm]
  refine ⟨hMask, ?_, hEqOfX⟩
  rcases le_total x x' with hle | hle
  · exact hScoreLe u u' y y' x x' hu hu' hle (hMask ▸ hx') hMask hy hy' hcoll
      (fun r hc => (hSame r hc).2)
  · have hrev := hScoreLe u' u y' y x' x hu' hu hle (hMask.symm ▸ hx) hMask.symm hy' hy
      (fun r i => (hcoll r i).symm) (fun r hc => by
        have hc' : (r ∉ maskE0 A0 u) ∨
            (r ∈ maskE0 A0 u ∧ rankIn (maskE0 A0 u) r < min x x') ∨
            (r ∈ maskE0 A0 u ∧ max x x' ≤ rankIn (maskE0 A0 u) r) := by
          rw [← hMask, min_comm, max_comm] at hc; exact hc
        exact (hSame r hc').2.symm)
    linarith

/-! ### Part 2: Definition 2 (`Box`, `canonicalPath`, `BoxTree`) and Theorem 1 -/

/-- A nonempty integer box `∏_{i=1}^n [lo i, hi i]` in `ℕ^n`. -/
structure Box (n : ℕ) where
  lo : Fin n → ℕ
  hi : Fin n → ℕ
  hle : ∀ i : Fin n, lo i ≤ hi i
  deriving DecidableEq

/-- Membership `x ∈ B` for an integer box `B`. -/
def Box.mem {n : ℕ} (B : Box n) (x : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, B.lo i ≤ x i ∧ x i ≤ B.hi i

/-- The `ℓ₁`-diameter `s(B) = ∑_i (hi i - lo i)`. -/
def Box.diam {n : ℕ} (B : Box n) : ℕ :=
  ∑ i : Fin n, (B.hi i - B.lo i)

/-- Prefix sum of side lengths strictly before coordinate `i`. -/
def Box.pref {n : ℕ} (B : Box n) (i : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), (B.hi j - B.lo j)

/-- Replace coordinate `k` of box `B` with `[a, b]`. -/
def Box.replaceCoord {n : ℕ} (B : Box n) (k : Fin n) (a b : ℕ) (hab : a ≤ b) : Box n where
  lo := Function.update B.lo k a
  hi := Function.update B.hi k b
  hle := fun i => by
    by_cases h : i = k
    · subst h; simp [hab]
    · simp [h, B.hle i]

/-- Canonical monotone unit-step path `γ_B : {0, …, s(B)} → B`. -/
def canonicalPath {n : ℕ} (B : Box n) (w : ℕ) : Fin n → ℕ :=
  fun i => B.lo i + min (w - B.pref i) (B.hi i - B.lo i)

theorem canonicalPath_mem {n : ℕ} (B : Box n) (w : ℕ) : B.mem (canonicalPath B w) := by
  intro i
  unfold canonicalPath
  have hle := B.hle i
  constructor
  · omega
  · have := min_le_right (w - B.pref i) (B.hi i - B.lo i)
    omega

private theorem sum_min_sub_pref : ∀ (n : ℕ) (d : Fin n → ℕ) (w : ℕ),
    w ≤ ∑ i : Fin n, d i →
    ∑ i : Fin n, min (w - ∑ j ∈ Finset.univ.filter (· < i), d j) (d i) = w
  | 0, _, w, hw => by simp at hw; simp [hw]
  | n + 1, d, w, hw => by
    rw [Fin.sum_univ_castSucc] at hw ⊢
    set P := ∑ i : Fin n, d i.castSucc
    have hpref_cast : ∀ i : Fin n,
        ∑ j ∈ Finset.univ.filter (· < i.castSucc), d j =
        ∑ j ∈ Finset.univ.filter (· < i), d j.castSucc := by
      intro i
      have hEq : Finset.univ.filter (fun j : Fin (n + 1) => j < i.castSucc) =
          (Finset.univ.filter (fun j : Fin n => j < i)).image Fin.castSucc := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj
          refine ⟨⟨j.val, lt_trans hj i.isLt⟩, ?_, Fin.ext rfl⟩
          exact hj
        · rintro ⟨j', hj', rfl⟩
          exact hj'
      rw [hEq, Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective n h)]
    have hpref_last : ∑ j ∈ Finset.univ.filter (· < Fin.last n), d j = P := by
      have hEq : Finset.univ.filter (fun j : Fin (n + 1) => j < Fin.last n) =
          Finset.univ.image Fin.castSucc := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj
          exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
        · rintro ⟨j', rfl⟩
          exact j'.isLt
      rw [hEq, Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective n h)]
    simp_rw [hpref_cast]
    rw [hpref_last]
    by_cases hwP : w ≤ P
    · have hih := sum_min_sub_pref n (fun i => d i.castSucc) w hwP
      rw [hih, Nat.sub_eq_zero_of_le hwP, Nat.zero_min, add_zero]
    · push_neg at hwP
      have hsum_all : ∑ i : Fin n,
          min (w - ∑ j ∈ Finset.univ.filter (· < i), d j.castSucc) (d i.castSucc) = P := by
        apply Finset.sum_congr rfl
        intro i _
        have hleP : (∑ j ∈ Finset.univ.filter (· < i), d j.castSucc) + d i.castSucc ≤ P := by
          have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
          have hni : i ∉ Finset.univ.filter (· < i) := by simp
          calc (∑ j ∈ Finset.univ.filter (· < i), d (Fin.castSucc j)) + d i.castSucc
              = ∑ j ∈ insert i (Finset.univ.filter (· < i)), d (Fin.castSucc j) := by
                  rw [Finset.sum_insert hni, add_comm]
            _ ≤ ∑ j ∈ Finset.univ, d (Fin.castSucc j) :=
                  Finset.sum_le_sum_of_subset hsub
        exact min_eq_right (by omega)
      rw [hsum_all]
      have hlast : min (w - P) (d (Fin.last n)) = w - P := min_eq_left (by omega)
      rw [hlast]
      omega

theorem canonicalPath_sum {n : ℕ} (B : Box n) {w : ℕ} (hw : w ≤ B.diam) :
    ∑ i : Fin n, canonicalPath B w i = (∑ i : Fin n, B.lo i) + w := by
  unfold canonicalPath
  rw [Finset.sum_add_distrib]
  congr 1
  exact sum_min_sub_pref n (fun i => B.hi i - B.lo i) w hw

/-- Definition 2: A `t`-separated box tree rooted at `B`. -/
inductive BoxTree (n t : ℕ) : Box n → Type
  | leaf (B : Box n) : BoxTree n t B
  | node (B : Box n) (k : Fin n) (r : ℕ) (hr : 0 < r)
      (lo hi : Fin r → ℕ)
      (hle : ∀ l, lo l ≤ hi l)
      (hsub : ∀ l, B.lo k ≤ lo l ∧ hi l ≤ B.hi k)
      (hsep : ∀ l₁ l₂ : Fin r, l₁ < l₂ → hi l₁ + t ≤ lo l₂)
      (children : (l : Fin r) → BoxTree n t (B.replaceCoord k (lo l) (hi l) (hle l))) :
      BoxTree n t B

/-- A leaf path in a `t`-separated box tree `T`. -/
inductive BoxTree.Leaf {n t : ℕ} : {B : Box n} → BoxTree n t B → Type
  | here {B : Box n} : BoxTree.Leaf (BoxTree.leaf (n := n) (t := t) B)
  | step {B k r hr lo hi hle hsub hsep ch} (l : Fin r) (sub : BoxTree.Leaf (ch l)) :
      BoxTree.Leaf (BoxTree.node B k r hr lo hi hle hsub hsep ch)

/-- The leaf box associated with a leaf path. -/
def BoxTree.Leaf.box {n t : ℕ} : {B : Box n} → {T : BoxTree n t B} → BoxTree.Leaf T → Box n
  | B, .leaf _, .here => B
  | _, .node _ _ _ _ _ _ _ _ _ _, .step _ sub => sub.box

theorem BoxTree.Leaf.box_sub {n t : ℕ} :
    {B : Box n} → {T : BoxTree n t B} → (L : BoxTree.Leaf T) →
    ∀ x : Fin n → ℕ, L.box.mem x → B.mem x
  | _, .leaf _, .here, _, hx => hx
  | B, .node _ k _ _ lo hi hle hsub _ _, .step l sub, x, hx => by
    have hchild := sub.box_sub x hx
    intro i
    have hi' := hchild i
    by_cases hik : i = k
    · subst hik
      simp only [Box.replaceCoord, Function.update_self] at hi'
      have hs := hsub l
      omega
    · simpa [Box.replaceCoord, Function.update_of_ne hik] using hi'

/-- Core separation lemma: two leaves of the same `t`-separated box tree containing points
    at `ℓ_∞`-distance `< t` must be the same leaf. -/
theorem BoxTree.Leaf.eq_of_close {n t : ℕ} :
    {B : Box n} → {T : BoxTree n t B} → (L₁ L₂ : BoxTree.Leaf T) →
    {x x' : Fin n → ℕ} → L₁.box.mem x → L₂.box.mem x' →
    (∀ i : Fin n, Int.natAbs ((x i : ℤ) - (x' i : ℤ)) < t) →
    L₁ = L₂
  | _, .leaf _, .here, .here, _, _, _, _, _ => rfl
  | B, .node _ k _ _ lo hi hle _ hsep _, .step l₁ s₁, .step l₂ s₂, x, x', hx, hx', hclose => by
    by_cases hl : l₁ = l₂
    · subst hl
      congr 1
      exact eq_of_close s₁ s₂ hx hx' hclose
    · exfalso
      have hx1 := (s₁.box_sub x hx) k
      have hx2 := (s₂.box_sub x' hx') k
      simp only [Box.replaceCoord, Function.update_self] at hx1 hx2
      have hck := hclose k
      rcases lt_or_gt_of_ne hl with hlt | hgt
      · have hs := hsep l₁ l₂ hlt
        omega
      · have hs := hsep l₂ l₁ hgt
        omega

/-- Every `BoxTree` has a nonempty `Leaf` type. -/
def BoxTree.leafNonempty {n t : ℕ} : {B : Box n} → (T : BoxTree n t B) → Nonempty (BoxTree.Leaf T)
  | _, .leaf _ => ⟨.here⟩
  | _, .node _ _ _ hr _ _ _ _ _ ch =>
    let ⟨sub⟩ := leafNonempty (ch ⟨0, hr⟩)
    ⟨.step ⟨0, hr⟩ sub⟩

/-- Decidable equality on `BoxTree.Leaf T`. -/
def BoxTree.leafDecEq {n t : ℕ} : {B : Box n} → (T : BoxTree n t B) → DecidableEq (BoxTree.Leaf T)
  | _, .leaf _ => fun a b => by cases a; cases b; exact isTrue rfl
  | _, .node _ _ _ _ _ _ _ _ _ ch => fun a b => by
    cases a with
    | step l₁ s₁ =>
      cases b with
      | step l₂ s₂ =>
        by_cases hl : l₁ = l₂
        · subst hl
          match leafDecEq (ch l₁) s₁ s₂ with
          | isTrue hs => subst hs; exact isTrue rfl
          | isFalse hs => exact isFalse (fun h => hs (by cases h; rfl))
        · exact isFalse (fun h => hl (by cases h; rfl))

/-- Fintype instance on `BoxTree.Leaf T`. -/
def BoxTree.leafFintype {n t : ℕ} : {B : Box n} → (T : BoxTree n t B) → Fintype (BoxTree.Leaf T)
  | _, .leaf _ =>
    { elems := {.here}
      complete := fun L => by cases L; simp }
  | _, .node _ _ r _ _ _ _ _ _ ch =>
    letI : ∀ l : Fin r, Fintype (BoxTree.Leaf (ch l)) := fun l => leafFintype (ch l)
    Fintype.ofEquiv (Σ l : Fin r, BoxTree.Leaf (ch l))
      { toFun := fun ⟨l, s⟩ => .step l s
        invFun := fun | .step l s => ⟨l, s⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun | .step _ _ => rfl }

instance {n t : ℕ} {B : Box n} (T : BoxTree n t B) : DecidableEq (BoxTree.Leaf T) :=
  BoxTree.leafDecEq T

instance {n t : ℕ} {B : Box n} (T : BoxTree n t B) : Fintype (BoxTree.Leaf T) :=
  BoxTree.leafFintype T

instance {n t : ℕ} {B : Box n} (T : BoxTree n t B) : Nonempty (BoxTree.Leaf T) :=
  BoxTree.leafNonempty T

/-- Root box `∏_{i=1}^n [0, j_i]` for a mask-size tuple `j : Fin n → ℕ`. -/
def rootBox {n : ℕ} (j : Fin n → ℕ) : Box n where
  lo := fun _ => 0
  hi := j
  hle := fun _ => Nat.zero_le _

/-- Group-level base word subtype `U₀ = (A₀^m)^n`. -/
abbrev GroupBaseWord (d m n : ℕ) (A0 : Finset (Fin d → Fin 2)) :=
  { u : Fin n → Fin m → Fin d → Fin 2 // ∀ i r, u i r ∈ A0 }

/-- Mask-size vector `j(u) = (|M(u_1)|, …, |M(u_n)|)`. -/
def maskSizes {d m n : ℕ} (A0 : Finset (Fin d → Fin 2))
    (u : Fin n → Fin m → Fin d → Fin 2) : Fin n → ℕ :=
  fun i => (maskE0 A0 (u i)).card

/-- Group-level score quotient `z(y) = (S(y) - L) / g` (in `ℕ`, for `y ∈ B_grp`). -/
def grpQuot {d m : ℕ} (S : (Fin d → Fin 2) → ℤ) (g : ℕ) (L : ℤ)
    (y : Fin m → Fin d → Fin 2) : ℕ :=
  ((scoreSum S y - L) / (g : ℤ)).toNat

/-- Group-level score residue `e(y) = (S(y) - L) mod g` (in `Fin g`, for `g > 0`). -/
def grpRem {d m : ℕ} (S : (Fin d → Fin 2) → ℤ) (g : ℕ) (hg : 0 < g) (L : ℤ)
    (y : Fin m → Fin d → Fin 2) : Fin g :=
  ⟨((scoreSum S y - L) % (g : ℤ)).toNat, by
    have hgZ : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg
    have h1 := Int.emod_lt_of_pos (scoreSum S y - L) hgZ
    have h2 := Int.emod_nonneg (scoreSum S y - L) (ne_of_gt hgZ)
    omega⟩

/-- Group-level filtered codebook `B_grp = {y ∈ B₀^m : L ≤ S(y) ≤ L + g*t - 1}`. -/
def grpCodeB {d m : ℕ} (B0 : Finset (Fin d → Fin 2))
    (S : (Fin d → Fin 2) → ℤ) (g t : ℕ) (L : ℤ) : Finset (Fin m → Fin d → Fin 2) :=
  Finset.univ.filter (fun y => (∀ r, y r ∈ B0) ∧ L ≤ scoreSum S y ∧ scoreSum S y ≤ L + (g : ℤ) * t - 1)

/-- Residue-partitioned Stage-1 codebook `𝓑` (before flattening to `Fin (n * (m * d)) → Fin 2`). -/
def stage1CodeB {d m n : ℕ} (B0 : Finset (Fin d → Fin 2))
    (S : (Fin d → Fin 2) → ℤ) (g : ℕ) (hg : 0 < g) (t T : ℕ) (L : ℤ)
    (L_e : (Fin n → Fin g) → ℤ) : Finset (Fin (n * (m * d)) → Fin 2) :=
  (Finset.univ.filter (fun y : Fin n → Fin m → Fin d → Fin 2 =>
    (∀ i, y i ∈ grpCodeB B0 S g t L) ∧
    L_e (fun i => grpRem S g hg L (y i)) ≤ (∑ i : Fin n, (grpQuot S g L (y i) : ℤ)) ∧
    (∑ i : Fin n, (grpQuot S g L (y i) : ℤ)) ≤ L_e (fun i => grpRem S g hg L (y i)) + T - 1)).image
    (fun y => flattenWord (fun i => flattenWord (y i)))

set_option maxHeartbeats 800000 in
/-- Theorem 1 (Adaptive Box-Tree Splitting Generates a Path-Allowance System). -/
def adaptive_box_tree_pa {d m n t T g : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) (ht : 0 < t) (hT : 0 < T) (hg : 0 < g)
    (A0 B0 : Finset (Fin d → Fin 2))
    (hA0 : A0.Nonempty) (hUD : IsAdderMACCode d A0 B0)
    (S : (Fin d → Fin 2) → ℤ) (hDrop : HasConstDrop A0 B0 S g)
    (L : ℤ) (L_e : (Fin n → Fin g) → ℤ)
    (T_tree : (j : Fin n → ℕ) → BoxTree n t (rootBox j))
    (hB_ne : (stage1CodeB (m := m) B0 S g hg t T L L_e).Nonempty) :
    PathAllowanceCode (n * (m * d)) T where
  P := Σ (u : GroupBaseWord d m n A0) (Λ : BoxTree.Leaf (T_tree (maskSizes A0 u.1))),
        Fin (Λ.box.diam / T + 1)
  P_nonempty := by
    obtain ⟨a0, ha0⟩ := hA0
    let u0 : GroupBaseWord d m n A0 := ⟨fun _ _ => a0, fun _ _ => ha0⟩
    obtain ⟨Λ0⟩ := BoxTree.leafNonempty (T_tree (maskSizes A0 u0.1))
    exact ⟨⟨u0, Λ0, ⟨0, Nat.succ_pos _⟩⟩⟩
  hN := Nat.mul_pos hn (Nat.mul_pos hm hd)
  hT := hT
  α := fun ⟨_, Λ, c⟩ => if c.val < Λ.box.diam / T then 0 else Λ.box.diam % T
  φ := fun ⟨u, Λ, c⟩ v =>
    flattenWord (fun i => flattenWord (sigma A0 (u.1 i) (canonicalPath Λ.box (c.val * T + v) i)))
  B := stage1CodeB B0 S g hg t T L L_e
  B_nonempty := hB_ne
  q := fun y_flat =>
    let y : Fin n → Fin m → Fin d → Fin 2 := fun i => unflattenWord (unflattenWord y_flat i)
    ((∑ i : Fin n, (grpQuot S g L (y i) : ℤ)) - L_e (fun i => grpRem S g hg L (y i))).toNat
  q_lt := by
    intro y_flat hy_flat
    simp only [stage1CodeB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy_flat
    obtain ⟨y, ⟨_, hlo, hhi⟩, rfl⟩ := hy_flat
    have hunf : ∀ i : Fin n, unflattenWord (unflattenWord (flattenWord (fun j => flattenWord (y j))) i) = y i := by
      intro i
      rw [flattenWord_leftInverse n (m * d), flattenWord_leftInverse m d]
    simp only [hunf]
    omega
  inv := by
    rintro ⟨u, Λ, c⟩ ⟨u', Λ', c'⟩ v v' hv hv' y_flat hy_flat y'_flat hy'_flat hcoll
    simp only [stage1CodeB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy_flat hy'_flat
    obtain ⟨y, ⟨hy_grp, hy_lo, hy_hi⟩, rfl⟩ := hy_flat
    obtain ⟨y', ⟨hy'_grp, hy'_lo, hy'_hi⟩, rfl⟩ := hy'_flat
    -- Unpack collision to each group i and block r
    have hcoll_grp : ∀ i : Fin n, ∀ r : Fin m, ∀ k : Fin d,
        (sigma A0 (u.1 i) (canonicalPath Λ.box (c.val * T + v) i) r k).1 + (y i r k).1 =
        (sigma A0 (u'.1 i) (canonicalPath Λ'.box (c'.val * T + v') i) r k).1 + (y' i r k).1 := by
      intro i r k
      have h1 := (flattenWord_sum_iff _ _ _ _).mp hcoll i
      exact (flattenWord_sum_iff _ _ _ _).mp h1 r k
    set x := canonicalPath Λ.box (c.val * T + v)
    set x' := canonicalPath Λ'.box (c'.val * T + v')
    have hx_le : ∀ i, x i ≤ (maskE0 A0 (u.1 i)).card := fun i =>
      ((Λ.box_sub x (canonicalPath_mem Λ.box _)) i).2
    have hx'_le : ∀ i, x' i ≤ (maskE0 A0 (u'.1 i)).card := fun i =>
      ((Λ'.box_sub x' (canonicalPath_mem Λ'.box _)) i).2
    -- Apply Lemma 1 in each group i
    have hL1 : ∀ i : Fin n,
        maskE0 A0 (u.1 i) = maskE0 A0 (u'.1 i) ∧
        scoreSum S (y i) - scoreSum S (y' i) = (g : ℤ) * ((x' i : ℤ) - (x i : ℤ)) ∧
        (x i = x' i → u.1 i = u'.1 i ∧ y i = y' i) := by
      intro i
      have hyi := (Finset.mem_filter.mp (hy_grp i)).2.1
      have hy'i := (Finset.mem_filter.mp (hy'_grp i)).2.1
      exact group_collision_law hUD hDrop (u.2 i) (u'.2 i) (hx_le i) (hx'_le i) hyi hy'i (hcoll_grp i)
    -- Hence maskSizes u = maskSizes u'
    have hMaskSizes : maskSizes A0 u.1 = maskSizes A0 u'.1 := by
      funext i; unfold maskSizes; rw [(hL1 i).1]
    -- Deduce residue equality, quotient shift, and |x_i - x'_i| < t
    have hGrpInfo : ∀ i : Fin n,
        grpRem S g hg L (y i) = grpRem S g hg L (y' i) ∧
        (grpQuot S g L (y i) : ℤ) - (grpQuot S g L (y' i) : ℤ) = (x' i : ℤ) - (x i : ℤ) ∧
        Int.natAbs ((x i : ℤ) - (x' i : ℤ)) < t := by
      intro i
      have hyi := (Finset.mem_filter.mp (hy_grp i)).2.2
      have hy'i := (Finset.mem_filter.mp (hy'_grp i)).2.2
      have hshift := (hL1 i).2.1
      have hg_pos : (0 : ℤ) < g := Int.natCast_pos.mpr hg
      have hdiv1 := Int.mul_ediv_add_emod (scoreSum S (y i) - L) (g : ℤ)
      have hdiv2 := Int.mul_ediv_add_emod (scoreSum S (y' i) - L) (g : ℤ)
      have hrem1_nn := Int.emod_nonneg (scoreSum S (y i) - L) (ne_of_gt hg_pos)
      have hrem1_lt := Int.emod_lt_of_pos (scoreSum S (y i) - L) hg_pos
      have hrem2_nn := Int.emod_nonneg (scoreSum S (y' i) - L) (ne_of_gt hg_pos)
      have hrem2_lt := Int.emod_lt_of_pos (scoreSum S (y' i) - L) hg_pos
      have hq1_nn : 0 ≤ (scoreSum S (y i) - L) / (g : ℤ) :=
        Int.ediv_nonneg (by omega) (le_of_lt hg_pos)
      have hq2_nn : 0 ≤ (scoreSum S (y' i) - L) / (g : ℤ) :=
        Int.ediv_nonneg (by omega) (le_of_lt hg_pos)
      -- (S(y i) - L) - (S(y' i) - L) = g * (x' i - x i)
      have hdiff_eq : (g : ℤ) * ((scoreSum S (y i) - L) / (g : ℤ) -
          (scoreSum S (y' i) - L) / (g : ℤ) - ((x' i : ℤ) - (x i : ℤ))) =
          (scoreSum S (y' i) - L) % (g : ℤ) - (scoreSum S (y i) - L) % (g : ℤ) := by
        linarith
      -- Since |rem2 - rem1| < g and g divides it, rem1 = rem2
      have hrem_eq : (scoreSum S (y i) - L) % (g : ℤ) = (scoreSum S (y' i) - L) % (g : ℤ) := by
        set k := (scoreSum S (y i) - L) / (g : ℤ) - (scoreSum S (y' i) - L) / (g : ℤ) -
          ((x' i : ℤ) - (x i : ℤ))
        have h1 : (g : ℤ) * k < (g : ℤ) := by linarith
        have h2 : -(g : ℤ) < (g : ℤ) * k := by linarith
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hdiff_eq
        linarith
      have hq_eq : (scoreSum S (y i) - L) / (g : ℤ) - (scoreSum S (y' i) - L) / (g : ℤ) =
          (x' i : ℤ) - (x i : ℤ) := by
        rw [hrem_eq, sub_self] at hdiff_eq
        rcases mul_eq_zero.mp hdiff_eq with hg0 | h0
        · omega
        · linarith
      have hq1_cast : (grpQuot S g L (y i) : ℤ) = (scoreSum S (y i) - L) / (g : ℤ) := by
        unfold grpQuot; exact Int.toNat_of_nonneg hq1_nn
      have hq2_cast : (grpQuot S g L (y' i) : ℤ) = (scoreSum S (y' i) - L) / (g : ℤ) := by
        unfold grpQuot; exact Int.toNat_of_nonneg hq2_nn
      refine ⟨?_, ?_, ?_⟩
      · apply Fin.ext; simp [grpRem, hrem_eq]
      · rw [hq1_cast, hq2_cast]; exact hq_eq
      · have hbd1 : (scoreSum S (y i) - scoreSum S (y' i)) < (g : ℤ) * t := by linarith
        have hbd2 : -((g : ℤ) * t) < scoreSum S (y i) - scoreSum S (y' i) := by linarith
        rw [hshift] at hbd1 hbd2
        have hlt1 : (x' i : ℤ) - (x i : ℤ) < t := by nlinarith
        have hlt2 : -(t : ℤ) < (x' i : ℤ) - (x i : ℤ) := by nlinarith
        omega
    -- Leaves Λ and Λ' lie in the same box tree T_tree (maskSizes A0 u.1), hence Λ = Λ'
    have hΛ_heq : HEq Λ Λ' := by
      have hcast : ∀ (j₁ j₂ : Fin n → ℕ) (hj : j₁ = j₂)
          (L₁ : BoxTree.Leaf (T_tree j₁)) (L₂ : BoxTree.Leaf (T_tree j₂)),
          L₁.box.mem x → L₂.box.mem x' →
          (∀ i, Int.natAbs ((x i : ℤ) - (x' i : ℤ)) < t) → HEq L₁ L₂ := by
        rintro j _ rfl L₁ L₂ h1 h2 hcl
        exact heq_of_eq (BoxTree.Leaf.eq_of_close L₁ L₂ h1 h2 hcl)
      exact hcast _ _ hMaskSizes Λ Λ' (canonicalPath_mem Λ.box _) (canonicalPath_mem Λ'.box _)
        (fun i => (hGrpInfo i).2.2)
    have hBox_eq : Λ.box = Λ'.box := by
      have hcast : ∀ (j₁ j₂ : Fin n → ℕ) (hj : j₁ = j₂)
          (L₁ : BoxTree.Leaf (T_tree j₁)) (L₂ : BoxTree.Leaf (T_tree j₂)),
          HEq L₁ L₂ → L₁.box = L₂.box := by
        rintro j _ rfl L₁ L₂ h; cases eq_of_heq h; rfl
      exact hcast _ _ hMaskSizes Λ Λ' hΛ_heq
    -- Unflatten score q
    have hunf_y : ∀ i : Fin n, unflattenWord (unflattenWord (flattenWord (fun j => flattenWord (y j))) i) = y i := by
      intro i; rw [flattenWord_leftInverse n (m * d), flattenWord_leftInverse m d]
    have hunf_y' : ∀ i : Fin n, unflattenWord (unflattenWord (flattenWord (fun j => flattenWord (y' j))) i) = y' i := by
      intro i; rw [flattenWord_leftInverse n (m * d), flattenWord_leftInverse m d]
    set qy := ((∑ i : Fin n, (grpQuot S g L (y i) : ℤ)) - L_e (fun i => grpRem S g hg L (y i))).toNat
    set qy' := ((∑ i : Fin n, (grpQuot S g L (y' i) : ℤ)) - L_e (fun i => grpRem S g hg L (y' i))).toNat
    have hqy_cast : (qy : ℤ) = (∑ i : Fin n, (grpQuot S g L (y i) : ℤ)) -
        L_e (fun i => grpRem S g hg L (y i)) := Int.toNat_of_nonneg (by omega)
    have hqy'_cast : (qy' : ℤ) = (∑ i : Fin n, (grpQuot S g L (y' i) : ℤ)) -
        L_e (fun i => grpRem S g hg L (y' i)) := Int.toNat_of_nonneg (by omega)
    have hrem_vec : (fun i => grpRem S g hg L (y i)) = (fun i => grpRem S g hg L (y' i)) :=
      funext fun i => (hGrpInfo i).1
    -- Bound c.val * T + v ≤ Λ.box.diam
    have hw_le : c.val * T + v ≤ Λ.box.diam := by
      dsimp only at hv
      have hdiv := Nat.div_add_mod Λ.box.diam T
      split_ifs at hv with hlt
      · have : v = 0 := by omega
        subst this
        have : c.val * T ≤ T * (Λ.box.diam / T) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left T (le_of_lt hlt)
        omega
      · have hc_eq : c.val = Λ.box.diam / T := by have := c.isLt; omega
        rw [hc_eq, mul_comm]; omega
    have hw'_le : c'.val * T + v' ≤ Λ'.box.diam := by
      dsimp only at hv'
      have hdiv := Nat.div_add_mod Λ'.box.diam T
      split_ifs at hv' with hlt
      · have : v' = 0 := by omega
        subst this
        have : c'.val * T ≤ T * (Λ'.box.diam / T) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left T (le_of_lt hlt)
        omega
      · have hc'_eq : c'.val = Λ'.box.diam / T := by have := c'.isLt; omega
        rw [hc'_eq, mul_comm]; omega
    have hdiam_eq : Λ.box.diam = Λ'.box.diam := congrArg Box.diam hBox_eq
    have hlo_sum_eq : (∑ i : Fin n, (Λ.box.lo i : ℤ)) = ∑ i : Fin n, (Λ'.box.lo i : ℤ) := by
      exact Finset.sum_congr rfl fun i _ => by rw [hBox_eq]
    -- Compute q(y) - q(y') = (c' * T + v') - (c * T + v)
    have hq_diff : (qy : ℤ) - (qy' : ℤ) = ((c'.val * T + v' : ℕ) : ℤ) - ((c.val * T + v : ℕ) : ℤ) := by
      rw [hqy_cast, hqy'_cast, hrem_vec]
      have hsum_q : (∑ i : Fin n, (grpQuot S g L (y i) : ℤ)) -
          (∑ i : Fin n, (grpQuot S g L (y' i) : ℤ)) =
          ∑ i : Fin n, ((x' i : ℤ) - (x i : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (hGrpInfo i).2.1
      have hsum_x : (∑ i : Fin n, (x i : ℤ)) = (∑ i : Fin n, (Λ.box.lo i : ℤ)) + ((c.val * T + v : ℕ) : ℤ) := by
        have h := congrArg (Nat.cast (R := ℤ)) (canonicalPath_sum Λ.box hw_le)
        simpa [x] using h
      have hsum_x' : (∑ i : Fin n, (x' i : ℤ)) = (∑ i : Fin n, (Λ'.box.lo i : ℤ)) + ((c'.val * T + v' : ℕ) : ℤ) := by
        have h := congrArg (Nat.cast (R := ℤ)) (canonicalPath_sum Λ'.box hw'_le)
        simpa [x'] using h
      rw [Finset.sum_sub_distrib, hsum_x, hsum_x', hlo_sum_eq] at hsum_q
      linarith
    -- Deduce c.val = c'.val
    have hqy_lt : (qy : ℤ) < T := by omega
    have hqy'_lt : (qy' : ℤ) < T := by omega
    have hdiam_div : Λ.box.diam / T = Λ'.box.diam / T := congrArg (· / T) hdiam_eq
    have hc_eq : c.val = c'.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc_lt : c.val < Λ.box.diam / T := by
          have := c'.isLt; omega
        have hv0 : v = 0 := by dsimp only at hv; rw [if_pos hc_lt] at hv; omega
        subst hv0
        have hge : (T : ℤ) ≤ ((c'.val * T + v' : ℕ) : ℤ) - ((c.val * T + 0 : ℕ) : ℤ) := by
          push_cast; nlinarith
        omega
      · have hc'_lt : c'.val < Λ'.box.diam / T := by
          have := c.isLt; omega
        have hv'0 : v' = 0 := by dsimp only at hv'; rw [if_pos hc'_lt] at hv'; omega
        subst hv'0
        have hle : ((c'.val * T + 0 : ℕ) : ℤ) - ((c.val * T + v : ℕ) : ℤ) ≤ -(T : ℤ) := by
          push_cast; nlinarith
        omega
    -- Conclude clauses (i), (ii), (iii)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      generalize hc_v : c.val = cv
      generalize hc'_v : c'.val = cv'
      rw [hc_v, hc'_v] at hc_eq
      rw [hdiam_eq, hc_eq]
    · dsimp only
      simp only [hunf_y, hunf_y']
      change (qy : ℤ) - (qy' : ℤ) = (v' : ℤ) - (v : ℤ)
      rw [hq_diff, hc_eq]; push_cast; ring
    · intro hvv
      subst hvv
      have hx_eq : x = x' := by
        show canonicalPath Λ.box (c.val * T + v) = canonicalPath Λ'.box (c'.val * T + v)
        have h1 : c.val * T + v = c'.val * T + v := by rw [hc_eq]
        rw [h1]
        exact congrArg (fun B => canonicalPath B (c'.val * T + v)) hBox_eq
      have huy : ∀ i, u.1 i = u'.1 i ∧ y i = y' i := fun i => (hL1 i).2.2 (congrFun hx_eq i)
      have hu_eq : u = u' := Subtype.ext (funext fun i => (huy i).1)
      have hy_eq : y = y' := funext fun i => (huy i).2
      constructor
      · have hcast : ∀ (u₁ u₂ : GroupBaseWord d m n A0) (hu : u₁ = u₂)
            (L₁ : BoxTree.Leaf (T_tree (maskSizes A0 u₁.1)))
            (L₂ : BoxTree.Leaf (T_tree (maskSizes A0 u₂.1)))
            (c₁ : Fin (L₁.box.diam / T + 1)) (c₂ : Fin (L₂.box.diam / T + 1)),
            HEq L₁ L₂ → c₁.val = c₂.val →
            (⟨u₁, L₁, c₁⟩ : Σ (u : GroupBaseWord d m n A0)
              (Λ : BoxTree.Leaf (T_tree (maskSizes A0 u.1))), Fin (Λ.box.diam / T + 1)) =
            ⟨u₂, L₂, c₂⟩ := by
          rintro u₁ _ rfl L₁ L₂ c₁ c₂ hL hc
          cases eq_of_heq hL
          have : c₁ = c₂ := Fin.ext hc
          subst this; rfl
        exact hcast u u' hu_eq Λ Λ' c c' hΛ_heq hc_eq
      · rw [hy_eq]

/-! ### Part 3: Proposition 1 (Composable Path-Allowance Lift & Exact Counts) -/

/-- Total allowance `W(p) = ∑_{l=1}^J α(p_l)` across `J` copies. -/
def liftWeight {N T J : ℕ} (C : PathAllowanceCode N T) (p : Fin J → C.P) : ℕ :=
  ∑ l : Fin J, C.α (p l)

/-- Allowance box `∏_{l=1}^J [0, α(p_l)]`. -/
def allowanceBox {N T J : ℕ} (C : PathAllowanceCode N T) (p : Fin J → C.P) : Box J where
  lo := fun _ => 0
  hi := fun l => C.α (p l)
  hle := fun _ => Nat.zero_le _

theorem allowanceBox_diam {N T J : ℕ} (C : PathAllowanceCode N T) (p : Fin J → C.P) :
    (allowanceBox C p).diam = liftWeight C p := by
  simp [Box.diam, allowanceBox, liftWeight]

/-- Lifted second-user codebook `𝓑̃` of length `J * N`. -/
def liftCodeB {N T J U : ℕ} (C : PathAllowanceCode N T) (L : ℤ) :
    Finset (Fin (J * N) → Fin 2) :=
  (Finset.univ.filter (fun y : Fin J → Fin N → Fin 2 =>
    (∀ l, y l ∈ C.B) ∧
    L ≤ (∑ l : Fin J, (C.q (y l) : ℤ)) ∧
    (∑ l : Fin J, (C.q (y l) : ℤ)) ≤ L + U - 1)).image flattenWord

/-- Proposition 1 (Composable Path-Allowance Lift). -/
def pa_lift {N T J U : ℕ} (C : PathAllowanceCode N T)
    (hJ : 0 < J) (hU : 0 < U) (L : ℤ)
    (hB_ne : (liftCodeB (J := J) (U := U) C L).Nonempty) :
    PathAllowanceCode (J * N) U where
  P := Σ (p : Fin J → C.P), Fin (liftWeight C p / U + 1)
  P_nonempty := by
    obtain ⟨p0⟩ := C.P_nonempty
    exact ⟨⟨fun _ => p0, ⟨0, Nat.succ_pos _⟩⟩⟩
  hN := Nat.mul_pos hJ C.hN
  hT := hU
  α := fun ⟨p, c⟩ => if c.val < liftWeight C p / U then 0 else liftWeight C p % U
  φ := fun ⟨p, c⟩ v =>
    flattenWord (fun l => C.φ (p l) (canonicalPath (allowanceBox C p) (c.val * U + v) l))
  B := liftCodeB (U := U) C L
  B_nonempty := hB_ne
  q := fun y_flat =>
    ((∑ l : Fin J, (C.q (unflattenWord y_flat l) : ℤ)) - L).toNat
  q_lt := by
    intro y_flat hy_flat
    simp only [liftCodeB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy_flat
    obtain ⟨y, ⟨_, hlo, hhi⟩, rfl⟩ := hy_flat
    have hunf : unflattenWord (flattenWord y) = y := flattenWord_leftInverse J N y
    simp only [hunf]
    omega
  inv := by
    rintro ⟨p, c⟩ ⟨p', c'⟩ v v' hv hv' y_flat hy_flat y'_flat hy'_flat hcoll
    simp only [liftCodeB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy_flat hy'_flat
    obtain ⟨y, ⟨hyB, hy_lo, hy_hi⟩, rfl⟩ := hy_flat
    obtain ⟨y', ⟨hy'B, hy'_lo, hy'_hi⟩, rfl⟩ := hy'_flat
    have hcoll_l : ∀ l : Fin J, ∀ i : Fin N,
        (C.φ (p l) (canonicalPath (allowanceBox C p) (c.val * U + v) l) i).1 + (y l i).1 =
        (C.φ (p' l) (canonicalPath (allowanceBox C p') (c'.val * U + v') l) i).1 + (y' l i).1 :=
      (flattenWord_sum_iff _ _ _ _).mp hcoll
    set u := canonicalPath (allowanceBox C p) (c.val * U + v)
    set u' := canonicalPath (allowanceBox C p') (c'.val * U + v')
    have hu_le : ∀ l, u l ≤ C.α (p l) := fun l => (canonicalPath_mem (allowanceBox C p) _ l).2
    have hu'_le : ∀ l, u' l ≤ C.α (p' l) := fun l => (canonicalPath_mem (allowanceBox C p') _ l).2
    have hInv : ∀ l : Fin J,
        C.α (p l) = C.α (p' l) ∧
        ((C.q (y l) : ℤ) - (C.q (y' l) : ℤ) = (u' l : ℤ) - (u l : ℤ)) ∧
        (u l = u' l → p l = p' l ∧ y l = y' l) :=
      fun l => C.inv (p l) (p' l) (u l) (u' l) (hu_le l) (hu'_le l) (y l) (hyB l) (y' l) (hy'B l) (hcoll_l l)
    have hBox_eq : allowanceBox C p = allowanceBox C p' := by
      unfold allowanceBox
      congr 1
      funext l
      exact (hInv l).1
    have hW_eq : liftWeight C p = liftWeight C p' := by
      unfold liftWeight; exact Finset.sum_congr rfl fun l _ => (hInv l).1
    have hw_le : c.val * U + v ≤ (allowanceBox C p).diam := by
      rw [allowanceBox_diam]
      dsimp only at hv
      have hdiv := Nat.div_add_mod (liftWeight C p) U
      split_ifs at hv with hlt
      · have : v = 0 := by omega
        subst this
        have : c.val * U ≤ U * (liftWeight C p / U) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left U (le_of_lt hlt)
        omega
      · have hc_eq : c.val = liftWeight C p / U := by have := c.isLt; omega
        rw [hc_eq, mul_comm]; omega
    have hw'_le : c'.val * U + v' ≤ (allowanceBox C p').diam := by
      rw [allowanceBox_diam]
      dsimp only at hv'
      have hdiv := Nat.div_add_mod (liftWeight C p') U
      split_ifs at hv' with hlt
      · have : v' = 0 := by omega
        subst this
        have : c'.val * U ≤ U * (liftWeight C p' / U) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left U (le_of_lt hlt)
        omega
      · have hc'_eq : c'.val = liftWeight C p' / U := by have := c'.isLt; omega
        rw [hc'_eq, mul_comm]; omega
    have hunf_y : unflattenWord (flattenWord y) = y := flattenWord_leftInverse J N y
    have hunf_y' : unflattenWord (flattenWord y') = y' := flattenWord_leftInverse J N y'
    set qy := ((∑ l : Fin J, (C.q (y l) : ℤ)) - L).toNat
    set qy' := ((∑ l : Fin J, (C.q (y' l) : ℤ)) - L).toNat
    have hqy_cast : (qy : ℤ) = (∑ l : Fin J, (C.q (y l) : ℤ)) - L := Int.toNat_of_nonneg (by omega)
    have hqy'_cast : (qy' : ℤ) = (∑ l : Fin J, (C.q (y' l) : ℤ)) - L := Int.toNat_of_nonneg (by omega)
    have hq_diff : (qy : ℤ) - (qy' : ℤ) = ((c'.val * U + v' : ℕ) : ℤ) - ((c.val * U + v : ℕ) : ℤ) := by
      rw [hqy_cast, hqy'_cast]
      have hsum_q : (∑ l : Fin J, (C.q (y l) : ℤ)) - (∑ l : Fin J, (C.q (y' l) : ℤ)) =
          ∑ l : Fin J, ((u' l : ℤ) - (u l : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => (hInv l).2.1
      have hsum_u : (∑ l : Fin J, (u l : ℤ)) = ((c.val * U + v : ℕ) : ℤ) := by
        have h := congrArg (Nat.cast (R := ℤ)) (canonicalPath_sum (allowanceBox C p) hw_le)
        simpa [u, allowanceBox] using h
      have hsum_u' : (∑ l : Fin J, (u' l : ℤ)) = ((c'.val * U + v' : ℕ) : ℤ) := by
        have h := congrArg (Nat.cast (R := ℤ)) (canonicalPath_sum (allowanceBox C p') hw'_le)
        simpa [u', allowanceBox] using h
      rw [Finset.sum_sub_distrib, hsum_u, hsum_u'] at hsum_q
      linarith
    have hqy_lt : (qy : ℤ) < U := by omega
    have hqy'_lt : (qy' : ℤ) < U := by omega
    have hWdiv : liftWeight C p / U = liftWeight C p' / U := congrArg (· / U) hW_eq
    have hc_eq : c.val = c'.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc_lt : c.val < liftWeight C p / U := by
          have := c'.isLt; omega
        have hv0 : v = 0 := by dsimp only at hv; rw [if_pos hc_lt] at hv; omega
        subst hv0
        have hge : (U : ℤ) ≤ ((c'.val * U + v' : ℕ) : ℤ) - ((c.val * U + 0 : ℕ) : ℤ) := by
          push_cast; nlinarith
        omega
      · have hc'_lt : c'.val < liftWeight C p' / U := by
          have := c.isLt; omega
        have hv'0 : v' = 0 := by dsimp only at hv'; rw [if_pos hc'_lt] at hv'; omega
        subst hv'0
        have hle : ((c'.val * U + 0 : ℕ) : ℤ) - ((c.val * U + v : ℕ) : ℤ) ≤ -(U : ℤ) := by
          push_cast; nlinarith
        omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      generalize hc_v : c.val = cv
      generalize hc'_v : c'.val = cv'
      rw [hc_v, hc'_v] at hc_eq
      rw [hW_eq, hc_eq]
    · simp only [hunf_y, hunf_y']
      change (qy : ℤ) - (qy' : ℤ) = (v' : ℤ) - (v : ℤ)
      rw [hq_diff, hc_eq]; push_cast; ring
    · intro hvv
      subst hvv
      have hu_eq : u = u' := by
        show canonicalPath (allowanceBox C p) (c.val * U + v) =
          canonicalPath (allowanceBox C p') (c'.val * U + v)
        have h1 : c.val * U + v = c'.val * U + v := by rw [hc_eq]
        rw [h1]
        exact congrArg (fun B => canonicalPath B (c'.val * U + v)) hBox_eq
      have hpy : ∀ l, p l = p' l ∧ y l = y' l := fun l => (hInv l).2.2 (congrFun hu_eq l)
      have hp_eq : p = p' := funext fun l => (hpy l).1
      have hy_eq : y = y' := funext fun l => (hpy l).2
      constructor
      · subst hp_eq
        congr 1
        exact Fin.ext hc_eq
      · rw [hy_eq]

/-- Generating polynomial power coefficient identity:
    `[X^w] (∑ x ∈ S, X^(f x))^J = |{g : Fin J → α | (∀ l, g l ∈ S) ∧ ∑ l, f (g l) = w}|`. -/
theorem coeff_sum_X_pow_pow {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → ℕ) :
    ∀ (J w : ℕ),
      ((∑ x ∈ S, (Polynomial.X : Polynomial ℕ) ^ f x) ^ J).coeff w =
      (Finset.univ.filter (fun g : Fin J → α => (∀ l, g l ∈ S) ∧ ∑ l : Fin J, f (g l) = w)).card
  | 0, w => by
    simp only [pow_zero, Polynomial.coeff_one, IsEmpty.forall_iff, true_and, Fin.sum_univ_zero]
    by_cases hw : w = 0
    · subst hw; simp
    · simp [hw, Ne.symm hw]
  | J + 1, w => by
    rw [pow_succ, Polynomial.coeff_mul]
    have hcoeff1 : ∀ k, (∑ x ∈ S, (Polynomial.X : Polynomial ℕ) ^ f x).coeff k =
        (S.filter (fun x => f x = k)).card := by
      intro k
      have hlin := map_sum (Polynomial.lcoeff ℕ k) (fun x => (Polynomial.X : Polynomial ℕ) ^ f x) S
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow] at hlin
      rw [hlin, Finset.sum_boole]
      simp only [Nat.cast_id]
      congr 1
      ext x
      simp [eq_comm]
    simp_rw [coeff_sum_X_pow_pow S f J, hcoeff1]
    -- Partition Fin (J + 1) → α by the sum of the first J coordinates and the last coordinate
    have hPart : (Finset.univ.filter (fun g : Fin (J + 1) → α =>
        (∀ l, g l ∈ S) ∧ ∑ l : Fin (J + 1), f (g l) = w)).card =
      ∑ ab ∈ Finset.antidiagonal w,
        (Finset.univ.filter (fun g : Fin (J + 1) → α =>
          (∀ l, g l ∈ S) ∧ (∑ l : Fin J, f (g l.castSucc) = ab.1) ∧ f (g (Fin.last J)) = ab.2)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_antidiagonal]
        constructor
        · rintro ⟨hS, hsum⟩
          rw [Fin.sum_univ_castSucc] at hsum
          exact ⟨(∑ l : Fin J, f (g l.castSucc), f (g (Fin.last J))), hsum, hS, rfl, rfl⟩
        · rintro ⟨⟨a, b⟩, hab, hS, h1, h2⟩
          refine ⟨hS, ?_⟩
          rw [Fin.sum_univ_castSucc, h1, h2, hab]
      · intro ab₁ _ ab₂ _ hne
        exact Finset.disjoint_left.mpr fun g h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2
          exact hne (Prod.ext (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.symm.trans h2.2.2.2))
    rw [hPart]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ _
    rw [← Finset.card_product]
    symm
    apply Finset.card_bij (fun g _ => (fun l : Fin J => g l.castSucc, g (Fin.last J)))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨fun l => hg.1 l.castSucc, hg.2.1⟩, ⟨hg.1 (Fin.last J), hg.2.2⟩⟩
    · intro g₁ _ g₂ _ heq
      have h1 : (fun l : Fin J => g₁ l.castSucc) = (fun l : Fin J => g₂ l.castSucc) :=
        congrArg Prod.fst heq
      have h2 : g₁ (Fin.last J) = g₂ (Fin.last J) := congrArg Prod.snd heq
      funext l
      refine Fin.lastCases h2 (fun j => congrFun h1 j) l
    · rintro ⟨g₀, x₀⟩ hgx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hgx
      refine ⟨Fin.snoc g₀ x₀, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun l => Fin.lastCases (by simpa using hgx.2.1) (fun j => by simpa using hgx.1.1 j) l,
          ?_, by simpa using hgx.2.2⟩
        simpa using hgx.1.2
      · ext
        · simp
        · simp

/-- Proposition 1 exact cardinality formula for user 1:
    `|P̃| = ∑_w (1 + ⌊w/U⌋) [X^w] H(X)^J`. -/
theorem pa_lift_card_P {N T J U : ℕ} (C : PathAllowanceCode N T)
    (hJ : 0 < J) (hU : 0 < U) (L : ℤ)
    (hB_ne : (liftCodeB (J := J) (U := U) C L).Nonempty) :
    let H : Polynomial ℕ := ∑ p : C.P, Polynomial.X ^ C.α p
    Fintype.card (pa_lift C hJ hU L hB_ne).P =
      ∑ w ∈ (H ^ J).support, (1 + w / U) * (H ^ J).coeff w := by
  intro H
  change Fintype.card (Σ (p : Fin J → C.P), Fin (liftWeight C p / U + 1)) = _
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (H ^ J).support) (g := liftWeight C) (f := fun p : Fin J → C.P => liftWeight C p / U + 1)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin J → C.P)), liftWeight C p ∈ (H ^ J).support := by
    intro p _
    rw [Polynomial.mem_support_iff]
    have hc := coeff_sum_X_pow_pow (Finset.univ : Finset C.P) C.α J (liftWeight C p)
    change (H ^ J).coeff (liftWeight C p) ≠ 0
    rw [hc]
    exact Finset.card_ne_zero.mpr ⟨p, by simp [liftWeight]⟩
  rw [← hfib hmaps]
  apply Finset.sum_congr rfl
  intro w _
  have hcongr : ∑ x ∈ Finset.univ.filter (fun p : Fin J → C.P => liftWeight C p = w),
      (liftWeight C x / U + 1) =
      ∑ _x ∈ Finset.univ.filter (fun p : Fin J → C.P => liftWeight C p = w), (1 + w / U) := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [hp.2, add_comm]
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hc := coeff_sum_X_pow_pow (Finset.univ : Finset C.P) C.α J w
  change (Finset.univ.filter (fun p : Fin J → C.P => liftWeight C p = w)).card = (H ^ J).coeff w
  rw [hc]
  congr 1
  ext p
  unfold liftWeight
  simp

/-- Proposition 1 exact cardinality formula for user 2:
    `|𝓑̃| = ∑_{L ≤ s ≤ L+U-1} [X^s] Q(X)^J`. -/
theorem pa_lift_card_B {N T J U : ℕ} (C : PathAllowanceCode N T)
    (hJ : 0 < J) (hU : 0 < U) (L : ℤ)
    (hB_ne : (liftCodeB (J := J) (U := U) C L).Nonempty) :
    let Q : Polynomial ℕ := ∑ y ∈ C.B, Polynomial.X ^ C.q y
    (pa_lift C hJ hU L hB_ne).B.card =
      ∑ s ∈ (Q ^ J).support.filter (fun s : ℕ => L ≤ (s : ℤ) ∧ (s : ℤ) ≤ L + (U : ℤ) - 1),
        (Q ^ J).coeff s := by
  intro Q
  change (liftCodeB (J := J) (U := U) C L).card = _
  unfold liftCodeB
  rw [Finset.card_image_of_injective _ (flattenWord_injective J N)]
  set S_y := Finset.univ.filter (fun y : Fin J → Fin N → Fin 2 =>
    (∀ l, y l ∈ C.B) ∧
    L ≤ (∑ l : Fin J, (C.q (y l) : ℤ)) ∧
    (∑ l : Fin J, (C.q (y l) : ℤ)) ≤ L + U - 1)
  have hmaps : ∀ y ∈ S_y, (∑ l : Fin J, C.q (y l)) ∈
      (Q ^ J).support.filter (fun s : ℕ => L ≤ (s : ℤ) ∧ (s : ℤ) ≤ L + (U : ℤ) - 1) := by
    intro y hy
    simp only [S_y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Finset.mem_filter, Polynomial.mem_support_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hc := coeff_sum_X_pow_pow C.B C.q J (∑ l : Fin J, C.q (y l))
      change (Q ^ J).coeff (∑ l : Fin J, C.q (y l)) ≠ 0
      rw [hc]
      exact Finset.card_ne_zero.mpr ⟨y, by simp [hy.1]⟩
    · push_cast; exact hy.2.1
    · push_cast; exact hy.2.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_filter] at hs
  have hc := coeff_sum_X_pow_pow C.B C.q J s
  change (S_y.filter (fun y => ∑ l : Fin J, C.q (y l) = s)).card = (Q ^ J).coeff s
  rw [hc]
  congr 1
  ext y
  simp only [S_y, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hyB, _, _⟩, hsum⟩
    exact ⟨hyB, hsum⟩
  · rintro ⟨hyB, hsum⟩
    refine ⟨⟨hyB, ?_, ?_⟩, hsum⟩
    · have : (∑ l : Fin J, (C.q (y l) : ℤ)) = (s : ℤ) := by exact_mod_cast hsum
      rw [this]; exact hs.2.1
    · have : (∑ l : Fin J, (C.q (y l) : ℤ)) = (s : ℤ) := by exact_mod_cast hsum
      rw [this]; exact hs.2.2

end InfoTheory.PaperProofs.ZeroErrorMacAdder
