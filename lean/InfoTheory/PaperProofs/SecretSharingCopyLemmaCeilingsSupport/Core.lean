import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Core Definitions for Secret Sharing Copy-Lemma & Bounded-Arity Proof Ceilings

This module defines:
- Monotone access structures `MonotoneAccessStructure`
- Polymatroids `IsPolymatroid`, `IsGammaPolymatroid`, `IsNormalizedGammaPolymatroid`
- Csirmaz's quadratic profile `csirmazProfile` and its marginal/submodularity identities
- Multi-page glued extensions `GluedExt V Z m` and `IsMultiPageCopyExtension`
- Depth-`k` changing-spine copy histories `CopyHistory` and extension chains
- Local `r`-group linear representability `IsLocallyRGroupLinearRep` over arbitrary fields `F`
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings

/-! ### 1. Monotone Access Structures and Polymatroids -/

/-- A monotone access structure `Γ ⊆ 2^P` with `∅ ∉ Γ` and `P ∈ Γ`. -/
structure MonotoneAccessStructure (P : Type*) [Fintype P] [DecidableEq P] where
  qualified : Finset P → Prop
  monotone : ∀ ⦃A B : Finset P⦄, A ⊆ B → qualified A → qualified B
  empty_unqualified : ¬ qualified ∅
  univ_qualified : qualified Finset.univ

/-- The `{0, 1}`-valued qualification indicator `w : 2^P → {0, 1}`. -/
noncomputable def MonotoneAccessStructure.indicator {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (A : Finset P) : ℕ :=
  by classical exact if Γ.qualified A then 1 else 0

lemma MonotoneAccessStructure.indicator_empty {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) : Γ.indicator ∅ = 0 := by
  classical
  simp [MonotoneAccessStructure.indicator, Γ.empty_unqualified]

lemma MonotoneAccessStructure.indicator_univ {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) : Γ.indicator Finset.univ = 1 := by
  classical
  simp [MonotoneAccessStructure.indicator, Γ.univ_qualified]

lemma MonotoneAccessStructure.indicator_mono {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) {A B : Finset P} (hAB : A ⊆ B) :
    Γ.indicator A ≤ Γ.indicator B := by
  classical
  unfold MonotoneAccessStructure.indicator
  split_ifs with hA hB hB
  · exact le_rfl
  · exact absurd (Γ.monotone hAB hA) hB
  · exact Nat.zero_le 1
  · exact le_rfl

lemma MonotoneAccessStructure.indicator_le_one {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (A : Finset P) : Γ.indicator A ≤ 1 := by
  classical
  unfold MonotoneAccessStructure.indicator
  split_ifs <;> omega

/-- A real-valued polymatroid on a finite ground set `V`. -/
structure IsPolymatroid {V : Type*} [DecidableEq V] (h : Finset V → ℝ) : Prop where
  empty_eq_zero : h ∅ = 0
  mono : ∀ ⦃A B : Finset V⦄, A ⊆ B → h A ≤ h B
  submod : ∀ A B : Finset V, h (A ∪ B) + h (A ∩ B) ≤ h A + h B

/-- The submodularity defect `Δh(A, B) = h(A) + h(B) - h(A ∪ B) - h(A ∩ B)`. -/
def submodDefect {V : Type*} [DecidableEq V] (h : Finset V → ℝ) (A B : Finset V) : ℝ :=
  h A + h B - h (A ∪ B) - h (A ∩ B)

lemma IsPolymatroid.submodDefect_nonneg {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hh : IsPolymatroid h) (A B : Finset V) : 0 ≤ submodDefect h A B := by
  unfold submodDefect
  linarith [hh.submod A B]

lemma IsPolymatroid.nonneg {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hh : IsPolymatroid h) (A : Finset V) : 0 ≤ h A := by
  have := hh.mono (Finset.empty_subset A)
  rwa [hh.empty_eq_zero] at this

lemma IsPolymatroid.add {V : Type*} [DecidableEq V] {h₁ h₂ : Finset V → ℝ}
    (hh₁ : IsPolymatroid h₁) (hh₂ : IsPolymatroid h₂) :
    IsPolymatroid (fun X => h₁ X + h₂ X) where
  empty_eq_zero := by simp [hh₁.empty_eq_zero, hh₂.empty_eq_zero]
  mono _ _ hAB := add_le_add (hh₁.mono hAB) (hh₂.mono hAB)
  submod A B := by linarith [hh₁.submod A B, hh₂.submod A B]

lemma IsPolymatroid.smul {V : Type*} [DecidableEq V] {c : ℝ} (hc : 0 ≤ c) {h : Finset V → ℝ}
    (hh : IsPolymatroid h) :
    IsPolymatroid (fun X => c * h X) where
  empty_eq_zero := by simp [hh.empty_eq_zero]
  mono _ _ hAB := mul_le_mul_of_nonneg_left (hh.mono hAB) hc
  submod A B := by
    have := mul_le_mul_of_nonneg_left (hh.submod A B) hc
    linarith

lemma IsPolymatroid.sum {V ι : Type*} [DecidableEq V] (s : Finset ι)
    (f : ι → Finset V → ℝ) (hf : ∀ i ∈ s, IsPolymatroid (f i)) :
    IsPolymatroid (fun X => ∑ i ∈ s, f i X) where
  empty_eq_zero := Finset.sum_eq_zero fun i hi => (hf i hi).empty_eq_zero
  mono _ _ hAB := Finset.sum_le_sum fun i hi => (hf i hi).mono hAB
  submod A B := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => (hf i hi).submod A B

/-- A hitting coordinate `X ↦ 1_{X ∩ E ≠ ∅}` is a polymatroid. -/
def hittingCoord {V : Type*} [DecidableEq V] (E X : Finset V) : ℝ :=
  if (X ∩ E).Nonempty then 1 else 0

lemma isPolymatroid_hittingCoord {V : Type*} [DecidableEq V] (E : Finset V) :
    IsPolymatroid (hittingCoord E) where
  empty_eq_zero := by simp [hittingCoord]
  mono A B hAB := by
    unfold hittingCoord
    split_ifs with hA hB hB
    · exact le_rfl
    · exact absurd (hA.mono (Finset.inter_subset_inter_right hAB)) hB
    · exact zero_le_one
    · exact le_rfl
  submod A B := by
    unfold hittingCoord
    by_cases hA : (A ∩ E).Nonempty <;> by_cases hB : (B ∩ E).Nonempty
    · have hU : ((A ∪ B) ∩ E).Nonempty := hA.mono (Finset.inter_subset_inter_right Finset.subset_union_left)
      by_cases hI : (A ∩ (B ∩ E)).Nonempty <;> simp [hA, hB, hU, Finset.inter_assoc, hI]
    · have hU : ((A ∪ B) ∩ E).Nonempty := hA.mono (Finset.inter_subset_inter_right Finset.subset_union_left)
      have hI : ¬ (A ∩ (B ∩ E)).Nonempty := fun h => hB (h.mono Finset.inter_subset_right)
      simp [hA, hB, hU, Finset.inter_assoc, hI]
    · have hU : ((A ∪ B) ∩ E).Nonempty := hB.mono (Finset.inter_subset_inter_right Finset.subset_union_right)
      have hI : ¬ (A ∩ (B ∩ E)).Nonempty := fun h => hA (h.mono (Finset.inter_subset_inter_left Finset.inter_subset_right))
      simp [hA, hB, hU, Finset.inter_assoc, hI]
    · have hU : ¬ ((A ∪ B) ∩ E).Nonempty := by
        rintro ⟨x, hx⟩
        rw [Finset.mem_inter, Finset.mem_union] at hx
        rcases hx.1 with h1 | h2
        · exact hA ⟨x, Finset.mem_inter.mpr ⟨h1, hx.2⟩⟩
        · exact hB ⟨x, Finset.mem_inter.mpr ⟨h2, hx.2⟩⟩
      have hI : ¬ (A ∩ (B ∩ E)).Nonempty := fun h => hB (h.mono Finset.inter_subset_right)
      simp [hA, hB, hU, Finset.inter_assoc, hI]

/-- A `Γ`-polymatroid on `Option P` (`none` = dealer `d`, `some p` = participant `p`)
    with secret entropy `η > 0`. -/
structure IsGammaPolymatroid {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (η : ℝ) (h : Finset (Option P) → ℝ) : Prop where
  polymatroid : IsPolymatroid h
  secret_pos : 0 < η
  dealer_entropy : h {none} = η
  access_eq : ∀ A : Finset P,
    h (insert none (A.image some)) - h (A.image some) = (1 - (Γ.indicator A : ℝ)) * η

/-- A normalized `Γ`-polymatroid (`η = 1`). -/
abbrev IsNormalizedGammaPolymatroid {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (h : Finset (Option P) → ℝ) : Prop :=
  IsGammaPolymatroid Γ 1 h

/-! ### 2. Csirmaz's Quadratic Profile `g_U` -/

/-- Csirmaz's quadratic profile `g_U(A) = |U| · |A ∩ U| - C(|A ∩ U|, 2)` on a finite set `U ⊆ V`. -/
def csirmazProfile {V : Type*} [DecidableEq V] (U A : Finset V) : ℕ :=
  U.card * (A ∩ U).card - (A ∩ U).card.choose 2

lemma choose_two_le_mul {t k : ℕ} (hk : k ≤ t) : k.choose 2 ≤ t * k := by
  have h1 : k.choose 2 ≤ k * k := by
    rw [Nat.choose_two_right]
    exact Nat.div_le_self _ _ |>.trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
  exact h1.trans (Nat.mul_le_mul_right k hk)

lemma csirmazProfile_eq_of_subset {V : Type*} [DecidableEq V] {U A : Finset V} (hAU : A ⊆ U) :
    csirmazProfile U A = U.card * A.card - A.card.choose 2 := by
  simp [csirmazProfile, Finset.inter_eq_left.mpr hAU]

lemma csirmazProfile_empty {V : Type*} [DecidableEq V] (U : Finset V) :
    csirmazProfile U ∅ = 0 := by
  simp [csirmazProfile]

lemma csirmazProfile_singleton {V : Type*} [DecidableEq V] {U : Finset V} {u : V} (hu : u ∈ U) :
    csirmazProfile U {u} = U.card := by
  have : ({u} : Finset V) ∩ U = {u} := Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hu)
  simp [csirmazProfile, this]

lemma csirmazProfile_int_cast {V : Type*} [DecidableEq V] (U A : Finset V) :
    (csirmazProfile U A : ℤ) = (U.card : ℤ) * (A ∩ U).card - ((A ∩ U).card.choose 2 : ℤ) := by
  unfold csirmazProfile
  have hle : (A ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
  exact Nat.cast_sub (choose_two_le_mul hle)

lemma two_mul_choose_two_int (n : ℕ) : (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  have hnat : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
  cases n with
  | zero => simp
  | succ m =>
    have : (2 : ℤ) * ↑((m + 1) * m / 2) = ↑((m + 1) * m) := by exact_mod_cast hnat
    push_cast at this ⊢
    linarith

lemma csirmazProfile_marginal_ge {V : Type*} [DecidableEq V] (U : Finset V)
    {A B : Finset V} (hAB : A ⊆ B) :
    ((B ∩ U) \ (A ∩ U)).card ≤ csirmazProfile U B - csirmazProfile U A := by
  set a := (A ∩ U).card
  set b := (B ∩ U).card
  set t := U.card
  have hab : a ≤ b := Finset.card_le_card (Finset.inter_subset_inter_right hAB)
  have hbt : b ≤ t := Finset.card_le_card Finset.inter_subset_right
  have hat : a ≤ t := hab.trans hbt
  have hdiff : ((B ∩ U) \ (A ∩ U)).card = b - a := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.inter_subset_inter_right hAB)]
  rw [hdiff]
  have h1 : (csirmazProfile U A : ℤ) = (t : ℤ) * a - (a.choose 2 : ℤ) := csirmazProfile_int_cast U A
  have h2 : (csirmazProfile U B : ℤ) = (t : ℤ) * b - (b.choose 2 : ℤ) := csirmazProfile_int_cast U B
  have hc1 := two_mul_choose_two_int a
  have hc2 := two_mul_choose_two_int b
  have hdiff_int : (2 : ℤ) * ((csirmazProfile U B : ℤ) - (csirmazProfile U A : ℤ)) =
      ((b : ℤ) - a) * (2 * t - b - a + 1) := by
    linarith
  have hge : (2 : ℤ) * ((b : ℤ) - a) ≤ (2 : ℤ) * ((csirmazProfile U B : ℤ) - (csirmazProfile U A : ℤ)) := by
    rw [hdiff_int]
    by_cases hEq : a = b
    · rw [hEq]; simp
    · have hlt : a < b := lt_of_le_of_ne hab hEq
      have hlt_z : (a : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast hlt
      have hbt_z : (b : ℤ) ≤ (t : ℤ) := Nat.cast_le.mpr hbt
      nlinarith
  have hge2 : ((b - a : ℕ) : ℤ) ≤ (csirmazProfile U B : ℤ) - (csirmazProfile U A : ℤ) := by
    rw [Nat.cast_sub hab]; linarith
  omega

lemma csirmazProfile_mono {V : Type*} [DecidableEq V] (U : Finset V)
    {A B : Finset V} (hAB : A ⊆ B) :
    csirmazProfile U A ≤ csirmazProfile U B := by
  have h := csirmazProfile_marginal_ge U hAB
  -- Careful: in ℕ, `csirmazProfile U B - csirmazProfile U A` could be 0 if A > B, so check directly via ℤ
  set a := (A ∩ U).card
  set b := (B ∩ U).card
  set t := U.card
  have hab : a ≤ b := Finset.card_le_card (Finset.inter_subset_inter_right hAB)
  have hbt : b ≤ t := Finset.card_le_card Finset.inter_subset_right
  have h1 := csirmazProfile_int_cast U A
  have h2 := csirmazProfile_int_cast U B
  have hc1 := two_mul_choose_two_int a
  have hc2 := two_mul_choose_two_int b
  have hge : (csirmazProfile U A : ℤ) ≤ (csirmazProfile U B : ℤ) := by
    have : (2 : ℤ) * ((csirmazProfile U B : ℤ) - (csirmazProfile U A : ℤ)) =
        ((b : ℤ) - a) * (2 * t - b - a + 1) := by linarith
    have : (0 : ℤ) ≤ ((b : ℤ) - a) * (2 * t - b - a + 1) := by nlinarith
    linarith
  exact_mod_cast hge

/-- Exact submodularity defect identity: `Δg_U(A, B) = |(A ∩ U) \ (B ∩ U)| · |(B ∩ U) \ (A ∩ U)|`. -/
lemma csirmazProfile_defect_int {V : Type*} [DecidableEq V] (U A B : Finset V) :
    (csirmazProfile U A : ℤ) + (csirmazProfile U B : ℤ) -
      (csirmazProfile U (A ∪ B) : ℤ) - (csirmazProfile U (A ∩ B) : ℤ) =
    (((A ∩ U) \ (B ∩ U)).card : ℤ) * (((B ∩ U) \ (A ∩ U)).card : ℤ) := by
  set Au := A ∩ U
  set Bu := B ∩ U
  have hU : (A ∪ B) ∩ U = Au ∪ Bu := Finset.union_inter_distrib_right A B U
  have hI : (A ∩ B) ∩ U = Au ∩ Bu := by
    ext x; simp only [Au, Bu, Finset.mem_inter]; tauto
  have h1 := csirmazProfile_int_cast U A
  have h2 := csirmazProfile_int_cast U B
  have h3 := csirmazProfile_int_cast U (A ∪ B)
  have h4 := csirmazProfile_int_cast U (A ∩ B)
  rw [hU] at h3
  rw [hI] at h4
  have hcard_union : (Au ∪ Bu).card + (Au ∩ Bu).card = Au.card + Bu.card :=
    Finset.card_union_add_card_inter Au Bu
  have hcard_sdiff1 : (Au \ Bu).card + (Au ∩ Bu).card = Au.card :=
    Finset.card_sdiff_add_card_inter Au Bu
  have hcard_sdiff2 : (Bu \ Au).card + (Au ∩ Bu).card = Bu.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter Bu Au
  have hcA := two_mul_choose_two_int Au.card
  have hcB := two_mul_choose_two_int Bu.card
  have hcU := two_mul_choose_two_int (Au ∪ Bu).card
  have hcI := two_mul_choose_two_int (Au ∩ Bu).card
  have hcu_z : ((Au ∪ Bu).card : ℤ) + ((Au ∩ Bu).card : ℤ) = (Au.card : ℤ) + (Bu.card : ℤ) := by
    exact_mod_cast hcard_union
  have hs1_z : ((Au \ Bu).card : ℤ) + ((Au ∩ Bu).card : ℤ) = (Au.card : ℤ) := by
    exact_mod_cast hcard_sdiff1
  have hs2_z : ((Bu \ Au).card : ℤ) + ((Au ∩ Bu).card : ℤ) = (Bu.card : ℤ) := by
    exact_mod_cast hcard_sdiff2
  nlinarith

/-- Decomposition of `g_U` as singletons plus unordered pairs (Eq. (2) of the paper). -/
lemma csirmazProfile_eq_singletons_add_pairs {V : Type*} [DecidableEq V] (U A : Finset V) :
    (csirmazProfile U A : ℝ) =
      (∑ u ∈ U, hittingCoord {u} A) +
      (∑ e ∈ U.powersetCard 2, hittingCoord e A) := by
  have hsing : (∑ u ∈ U, hittingCoord {u} A) = ((A ∩ U).card : ℝ) := by
    have : ∀ u ∈ U, hittingCoord {u} A = if u ∈ A then 1 else 0 := by
      intro u _
      unfold hittingCoord
      by_cases h : u ∈ A <;> simp [h]
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    congr 1
    congr 1
    ext x; simp [and_comm]
  have hpairs : (∑ e ∈ U.powersetCard 2, hittingCoord e A) =
      ((U.card.choose 2 - (U \ (A ∩ U)).card.choose 2 : ℕ) : ℝ) := by
    have hsplit : (∑ e ∈ U.powersetCard 2, hittingCoord e A) =
        (((U.powersetCard 2).filter (fun e => (A ∩ e).Nonempty)).card : ℝ) := by
      simp [hittingCoord, Finset.sum_boole]
    rw [hsplit]
    congr 1
    have hcompl : (U.powersetCard 2).filter (fun e => ¬ (A ∩ e).Nonempty) =
        (U \ (A ∩ U)).powersetCard 2 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.not_nonempty_iff_eq_empty]
      constructor
      · rintro ⟨⟨heU, he2⟩, hdisj⟩
        refine ⟨?_, he2⟩
        intro x hx
        rw [Finset.mem_sdiff]
        refine ⟨heU hx, ?_⟩
        intro hxA
        have : x ∈ A ∩ e := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxA).1, hx⟩
        rw [hdisj] at this
        exact Finset.notMem_empty x this
      · rintro ⟨heS, he2⟩
        refine ⟨⟨heS.trans Finset.sdiff_subset, he2⟩, ?_⟩
        ext x
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hxA hxe
        have := Finset.mem_sdiff.mp (heS hxe)
        exact this.2 (Finset.mem_inter.mpr ⟨hxA, this.1⟩)
    have htot : ((U.powersetCard 2).filter (fun e => (A ∩ e).Nonempty)).card +
        ((U.powersetCard 2).filter (fun e => ¬ (A ∩ e).Nonempty)).card =
        (U.powersetCard 2).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : (A ∩ e).Nonempty <;> simp [h]
    rw [hcompl, Finset.card_powersetCard, Finset.card_powersetCard] at htot
    omega
  rw [hsing, hpairs]
  have hle : (A ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
  have hsdiff : (U \ (A ∩ U)).card = U.card - (A ∩ U).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right]
  have hle2 : (U \ (A ∩ U)).card.choose 2 ≤ U.card.choose 2 :=
    Nat.choose_le_choose 2 (Finset.card_le_card Finset.sdiff_subset)
  rw [hsdiff] at hle2 ⊢
  -- Verify in ℤ and cast to ℝ
  suffices hZ : (csirmazProfile U A : ℤ) =
      ((A ∩ U).card : ℤ) + ((U.card.choose 2 : ℤ) - ((U.card - (A ∩ U).card).choose 2 : ℤ)) by
    have hcast : ((U.card.choose 2 - (U.card - (A ∩ U).card).choose 2 : ℕ) : ℤ) =
        (U.card.choose 2 : ℤ) - ((U.card - (A ∩ U).card).choose 2 : ℤ) := Nat.cast_sub hle2
    exact_mod_cast (by linarith : (csirmazProfile U A : ℤ) =
      ((A ∩ U).card : ℤ) + ((U.card.choose 2 - (U.card - (A ∩ U).card).choose 2 : ℕ) : ℤ))
  have h1 := csirmazProfile_int_cast U A
  have hcU := two_mul_choose_two_int U.card
  have hcA := two_mul_choose_two_int (A ∩ U).card
  have hcD := two_mul_choose_two_int (U.card - (A ∩ U).card)
  have hsub_z : ((U.card - (A ∩ U).card : ℕ) : ℤ) = (U.card : ℤ) - ((A ∩ U).card : ℤ) :=
    Nat.cast_sub hle
  rw [hsub_z] at hcD
  linarith

/-! ### 3. Multi-Page Glued Extensions and Copy Histories -/

/-- The `m`-page glued extension `V ×_Z [m]` of a ground set `V` along spine `Z ⊆ V`. -/
inductive GluedExt (V : Type*) (Z : Finset V) (m : ℕ) where
  | spine (v : {x : V // x ∈ Z})
  | page (i : Fin m) (v : {x : V // x ∉ Z})
  deriving DecidableEq

namespace GluedExt

variable {V : Type*} [DecidableEq V] (Z : Finset V) (m : ℕ)

/-- Equivalence with `{x // x ∈ Z} ⊕ (Fin m × {x // x ∉ Z})` for `Fintype`. -/
def equivSum : GluedExt V Z m ≃ {x : V // x ∈ Z} ⊕ (Fin m × {x : V // x ∉ Z}) where
  toFun
    | .spine v => Sum.inl v
    | .page i v => Sum.inr (i, v)
  invFun
    | Sum.inl v => .spine v
    | Sum.inr (i, v) => .page i v
  left_inv := by rintro (v | ⟨i, v⟩) <;> rfl
  right_inv := by rintro (v | ⟨i, v⟩) <;> rfl

instance [Fintype V] : Fintype (GluedExt V Z m) :=
  Fintype.ofEquiv _ (equivSum Z m).symm

/-- The page-`i` embedding `ι_i : V ↪ V ×_Z [m]` fixing `Z` pointwise. -/
def embed (i : Fin m) : V ↪ GluedExt V Z m where
  toFun v := if h : v ∈ Z then .spine ⟨v, h⟩ else .page i ⟨v, h⟩
  inj' a b hab := by
    by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
    · simp only [ha, hb, ↓reduceDIte, spine.injEq, Subtype.mk.injEq] at hab; exact hab
    · simp only [ha, hb, ↓reduceDIte, reduceCtorEq] at hab
    · simp only [ha, hb, ↓reduceDIte, reduceCtorEq] at hab
    · simp only [ha, hb, ↓reduceDIte, page.injEq, Subtype.mk.injEq] at hab; exact hab.2

lemma embed_of_mem {i : Fin m} {v : V} (hv : v ∈ Z) :
    embed Z m i v = .spine ⟨v, hv⟩ := by
  change (if h : v ∈ Z then GluedExt.spine ⟨v, h⟩ else GluedExt.page i ⟨v, h⟩) = _
  simp [hv]

lemma embed_of_notMem {i : Fin m} {v : V} (hv : v ∉ Z) :
    embed Z m i v = .page i ⟨v, hv⟩ := by
  change (if h : v ∈ Z then GluedExt.spine ⟨v, h⟩ else GluedExt.page i ⟨v, h⟩) = _
  simp [hv]

lemma embed_eq_of_mem {i j : Fin m} {v : V} (hv : v ∈ Z) :
    embed Z m i v = embed Z m j v := by
  rw [embed_of_mem Z m hv, embed_of_mem Z m hv]

/-- Page-`i` projection `X_i = ι_i⁻¹(X) ⊆ V`. -/
def pageProj [Fintype V] (i : Fin m) (X : Finset (GluedExt V Z m)) : Finset V :=
  Finset.univ.filter (fun v => embed Z m i v ∈ X)

/-- Spine trace `T = X ∩ Z ⊆ V`. -/
def spineTrace (X : Finset (GluedExt V Z m)) : Finset V :=
  Z.filter (fun v => ∃ h : v ∈ Z, GluedExt.spine ⟨v, h⟩ ∈ X)

lemma mem_pageProj [Fintype V] {i : Fin m} {X : Finset (GluedExt V Z m)} {v : V} :
    v ∈ pageProj Z m i X ↔ embed Z m i v ∈ X := by
  simp [pageProj]

lemma mem_spineTrace {X : Finset (GluedExt V Z m)} {v : V} :
    v ∈ spineTrace Z m X ↔ ∃ h : v ∈ Z, GluedExt.spine ⟨v, h⟩ ∈ X := by
  simp only [spineTrace, Finset.mem_filter]
  exact ⟨fun h => h.2, fun ⟨hv, hmem⟩ => ⟨hv, hv, hmem⟩⟩

lemma spineTrace_subset_pageProj [Fintype V] (i : Fin m) (X : Finset (GluedExt V Z m)) :
    spineTrace Z m X ⊆ pageProj Z m i X := by
  intro v hv
  rw [mem_spineTrace] at hv
  obtain ⟨hvZ, hmem⟩ := hv
  rw [mem_pageProj, embed_of_mem Z m hvZ]
  exact hmem

lemma pageProj_embed_same [Fintype V] (i : Fin m) (Y : Finset V) :
    pageProj Z m i (Y.image (embed Z m i)) = Y := by
  ext v
  simp only [mem_pageProj, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, hweq⟩
    have := (embed Z m i).injective hweq
    rwa [← this]
  · intro hv; exact ⟨v, hv, rfl⟩

lemma pageProj_embed_ne [Fintype V] {i r : Fin m} (hir : r ≠ i) (Y : Finset V) :
    pageProj Z m r (Y.image (embed Z m i)) = Y ∩ Z := by
  ext v
  simp only [mem_pageProj, Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨w, hw, hweq⟩
    by_cases hvZ : v ∈ Z <;> by_cases hwZ : w ∈ Z
    · simp only [embed_of_mem Z m hvZ, embed_of_mem Z m hwZ, spine.injEq, Subtype.mk.injEq] at hweq
      exact ⟨hweq ▸ hw, hvZ⟩
    · simp [embed_of_mem Z m hvZ, embed_of_notMem Z m hwZ] at hweq
    · simp [embed_of_notMem Z m hvZ, embed_of_mem Z m hwZ] at hweq
    · simp only [embed_of_notMem Z m hvZ, embed_of_notMem Z m hwZ, page.injEq] at hweq
      exact absurd hweq.1.symm hir
  · rintro ⟨hvY, hvZ⟩
    exact ⟨v, hvY, embed_eq_of_mem Z m hvZ⟩

lemma spineTrace_embed [Fintype V] (i : Fin m) (Y : Finset V) :
    spineTrace Z m (Y.image (embed Z m i)) = Y ∩ Z := by
  ext v
  simp only [mem_spineTrace, Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨hvZ, w, hwY, hweq⟩
    by_cases hwZ : w ∈ Z
    · simp only [embed_of_mem Z m hwZ, spine.injEq, Subtype.mk.injEq] at hweq
      exact ⟨hweq ▸ hwY, hvZ⟩
    · simp [embed_of_notMem Z m hwZ] at hweq
  · rintro ⟨hvY, hvZ⟩
    exact ⟨hvZ, v, hvY, embed_of_mem Z m hvZ⟩

lemma pageProj_univ [Fintype V] (i : Fin m) :
    pageProj Z m i Finset.univ = Finset.univ := by
  ext v; simp [mem_pageProj]

lemma spineTrace_univ [Fintype V] :
    spineTrace Z m (Finset.univ : Finset (GluedExt V Z m)) = Z := by
  ext v; simp [mem_spineTrace]

lemma mem_image_embed_iff {i : Fin m} {Y : Finset V} {v : V} :
    embed Z m i v ∈ Y.image (embed Z m i) ↔ v ∈ Y := by
  simp [(embed Z m i).injective.eq_iff]

end GluedExt

/-- Definition 1 (Multi-Page Copy Extension): `h'` on `V ×_Z [m]` is an `m`-page copy
    extension of `h` along spine `Z` if `h'` is a polymatroid with matching single-page
    marginals and full-union conditional independence `h'(V') = m h(V) - (m - 1) h(Z)`. -/
structure IsMultiPageCopyExtension {V : Type*} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (Z : Finset V) (m : ℕ) (h' : Finset (GluedExt V Z m) → ℝ) : Prop where
  polymatroid : IsPolymatroid h'
  marginals : ∀ (i : Fin m) (Y : Finset V), h' (Y.image (GluedExt.embed Z m i)) = h Y
  full_ci : h' Finset.univ = (m : ℝ) * h Finset.univ - ((m : ℝ) - 1) * h Z

/-- A depth-`k` changing-spine copy history with page counts `ms = [m₁, ..., mₖ]`. -/
inductive CopyHistory : (V : Type) → [Fintype V] → [DecidableEq V] → List ℕ → Type 1
  | nil {V : Type} [Fintype V] [DecidableEq V] : CopyHistory V []
  | cons {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {ms : List ℕ}
      (Z : Finset V) (rest : CopyHistory (GluedExt V Z m) ms) :
      CopyHistory V (m :: ms)

/-- Existence of a chain of multi-page copy extensions `h₀, h₁, ..., hₖ` along a history `H`. -/
def CopyExtensionChain {V : Type} [Fintype V] [DecidableEq V] :
    {ms : List ℕ} → CopyHistory V ms → (Finset V → ℝ) → Prop
  | [], .nil, h => IsPolymatroid h
  | m :: _, .cons Z rest, h =>
      IsPolymatroid h ∧ ∃ h' : Finset (GluedExt V Z m) → ℝ,
        IsMultiPageCopyExtension h Z m h' ∧ CopyExtensionChain rest h'

/-! ### 4. Local `r`-Group Linear Representability -/

/-- Definition 2 (Grouped Linear Representability): `h` is locally `r`-group linearly
    representable over field `F` if for any `r` subsets `A₁, ..., Aᵣ ⊆ V`, there exist
    a finite-dimensional `F`-vector space `W` and subspaces `W₁, ..., Wᵣ ≤ W` such that
    `dim_F (∑_{i ∈ I} W_i) = h(⋃_{i ∈ I} A_i)` for every `I ⊆ [r]`. -/
def IsLocallyRGroupLinearRep (F : Type*) [Field F] (r : ℕ)
    {V : Type*} [DecidableEq V] (h : Finset V → ℝ) : Prop :=
  ∀ A : Fin r → Finset V,
    ∃ (d : ℕ) (Ws : Fin r → Submodule F (Fin d → F)),
      ∀ I : Finset (Fin r),
        (Module.finrank F (⨆ i ∈ I, Ws i : Submodule F (Fin d → F)) : ℝ) =
          h (I.biUnion A)

/-- Extension chain where every stage `h_j` is locally `r`-group linearly representable
    over every field `F`. -/
def CopyExtensionChainLinearRep.{u} (r : ℕ) {V : Type} [Fintype V] [DecidableEq V] :
    {ms : List ℕ} → CopyHistory V ms → (Finset V → ℝ) → Prop
  | [], .nil, h =>
      IsPolymatroid h ∧ ∀ (F : Type u) [Field F], IsLocallyRGroupLinearRep F r h
  | m :: _, .cons Z rest, h =>
      IsPolymatroid h ∧
      (∀ (F : Type u) [Field F], IsLocallyRGroupLinearRep F r h) ∧
      ∃ h' : Finset (GluedExt V Z m) → ℝ,
        IsMultiPageCopyExtension h Z m h' ∧ CopyExtensionChainLinearRep r rest h'

end InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings
