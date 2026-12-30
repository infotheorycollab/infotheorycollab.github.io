import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Matroid-Stopped Inclusion–Exclusion (Lemma 1 & Remark 1)

Formalizes Lemma 1 (`lem:stopped-sieve`) — both the general `[0, 1]`-valued test bound
and the product `(1 - p)^{|D|}` bound — together with the two-model expectation corollary
(Remark 1, `rem:two-models`).
-/

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

open scoped BigOperators Classical
open Finset

section Deterministic

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]

/-- Linear independence of the indexed family `{v x : x ∈ T}`. -/
def IsIndep (v : ι → V) (T : Finset ι) : Prop :=
  LinearIndependent K (fun x : ↥T => v x)

/-- Inclusion–exclusion alternating difference `Δ_T f`. -/
def ieDiff (f : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T.card - A.card) * f A

/-- Suffix-shifted inclusion–exclusion difference `Δ_T f(· ∪ R)`. -/
def suffixDiff (f : Finset ι → ℝ) (T R : Finset ι) : ℝ :=
  ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T.card - A.card) * f (A ∪ R)

/-- Dependency count `L_D(T) = |{y ∈ D \ T : v y ∈ span {v x : x ∈ T}}|`. -/
noncomputable def depCount (v : ι → V) (D T : Finset ι) : ℕ :=
  ((D \ T).filter (fun y => v y ∈ Submodule.span K (v '' (T : Set ι)))).card

lemma isIndep_empty (v : ι → V) : IsIndep (K := K) v (∅ : Finset ι) :=
  linearIndependent_empty_type

lemma isIndep_insert_iff {v : ι → V} {T : Finset ι} {x : ι} (hx : x ∉ T)
    (hT : IsIndep (K := K) v T) :
    IsIndep (K := K) v (insert x T) ↔ v x ∉ Submodule.span K (v '' (T : Set ι)) := by
  unfold IsIndep at *
  have h1 : LinearIndependent K (fun y : ↥(insert x T) => v y) ↔
      LinearIndependent K (fun o : Option ↥T => o.casesOn' (v x) (fun t => v t)) := by
    let e : Option ↥T ≃ ↥(insert x T) :=
      { toFun := fun o => match o with
          | none => ⟨x, mem_insert_self x T⟩
          | some t => ⟨t.1, mem_insert_of_mem t.2⟩
        invFun := fun y =>
          if hy : y.1 = x then none
          else some ⟨y.1, (mem_insert.mp y.2).resolve_left hy⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some t =>
            have hne : t.1 ≠ x := fun h => hx (h ▸ t.2)
            simp [hne]
        right_inv := fun y => by
          by_cases hy : y.1 = x
          · ext; simp [hy]
          · ext; simp [hy] }
    have hcomp : (fun o : Option ↥T => o.casesOn' (v x) (fun t => v t)) =
        (fun y : ↥(insert x T) => v y) ∘ e := by
      funext o; cases o <;> rfl
    rw [hcomp]
    exact (linearIndependent_equiv e).symm
  rw [h1]
  have hrange : Set.range (fun t : ↥T => v t) = v '' (T : Set ι) := by
    ext z; simp
  rw [linearIndependent_option']
  rw [hrange]
  exact and_iff_right hT

lemma suffixDiff_empty_right (f : Finset ι → ℝ) (T : Finset ι) :
    suffixDiff f T ∅ = ieDiff f T := by
  simp [suffixDiff, ieDiff]

lemma suffixDiff_empty_left (f : Finset ι → ℝ) (R : Finset ι) :
    suffixDiff f ∅ R = f R := by
  simp [suffixDiff]

/-- Exact one-element expansion:
`Δ_T f(· ∪ ({x} ∪ R)) = Δ_T f(· ∪ R) + Δ_{T ∪ {x}} f(· ∪ R)`. -/
lemma suffixDiff_insert_right (f : Finset ι → ℝ) {T R : Finset ι} {x : ι} (hxT : x ∉ T) :
    suffixDiff f T (insert x R) = suffixDiff f T R + suffixDiff f (insert x T) R := by
  unfold suffixDiff
  rw [powerset_insert, sum_union]
  · have h1 : ∑ A ∈ T.powerset, (-1 : ℝ) ^ ((insert x T).card - A.card) * f (A ∪ R) =
        -(∑ A ∈ T.powerset, (-1 : ℝ) ^ (T.card - A.card) * f (A ∪ R)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun A hA => ?_
      have hle : A.card ≤ T.card := card_le_card (mem_powerset.mp hA)
      rw [card_insert_of_notMem hxT, Nat.succ_sub hle, pow_succ]
      ring
    have h2 : ∑ B ∈ T.powerset.image (insert x),
          (-1 : ℝ) ^ ((insert x T).card - B.card) * f (B ∪ R) =
        ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T.card - A.card) * f (A ∪ insert x R) := by
      rw [sum_image]
      · refine sum_congr rfl fun A hA => ?_
        have hxA : x ∉ A := fun h => hxT (mem_powerset.mp hA h)
        rw [card_insert_of_notMem hxT, card_insert_of_notMem hxA, Nat.succ_sub_succ_eq_sub,
          insert_union, union_insert]
      · intro A₁ hA₁ A₂ hA₂ heq
        have hx1 : x ∉ A₁ := fun h => hxT (mem_powerset.mp hA₁ h)
        have hx2 : x ∉ A₂ := fun h => hxT (mem_powerset.mp hA₂ h)
        have := congrArg (fun S => S.erase x) heq
        simpa [erase_insert hx1, erase_insert hx2] using this
    rw [h1, h2]
    ring
  · rw [disjoint_left]
    intro B hB1 hB2
    rcases mem_image.mp hB2 with ⟨A, _, rfl⟩
    exact hxT (mem_powerset.mp hB1 (mem_insert_self x A))

/-- For `f ∈ [0, 1]` on subsets of `D`, `|Δ_{T ∪ {x}} f(· ∪ R)| ≤ 2^{|T|}`. -/
lemma abs_suffixDiff_insert_le_two_pow {f : Finset ι → ℝ} {D T R : Finset ι} {x : ι}
    (hxT : x ∉ T) (hTR : insert x T ∪ R ⊆ D)
    (hf : ∀ A ⊆ D, 0 ≤ f A ∧ f A ≤ 1) :
    |suffixDiff f (insert x T) R| ≤ (2 : ℝ) ^ T.card := by
  have hsplit : suffixDiff f (insert x T) R =
      ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T.card - A.card) * (f (A ∪ insert x R) - f (A ∪ R)) := by
    have hrec := suffixDiff_insert_right f (R := R) hxT
    have : suffixDiff f (insert x T) R = suffixDiff f T (insert x R) - suffixDiff f T R := by
      linarith
    rw [this, suffixDiff, suffixDiff, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => by ring
  rw [hsplit]
  calc
    |∑ A ∈ T.powerset, (-1 : ℝ) ^ (T.card - A.card) * (f (A ∪ insert x R) - f (A ∪ R))|
        ≤ ∑ A ∈ T.powerset, |(-1 : ℝ) ^ (T.card - A.card) * (f (A ∪ insert x R) - f (A ∪ R))| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ T.powerset, (1 : ℝ) := by
          refine sum_le_sum fun A hA => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hA1 : A ∪ insert x R ⊆ D := by
            intro y hy
            apply hTR
            rcases mem_union.mp hy with hyA | hyR
            · exact mem_union_left _ (mem_insert_of_mem (mem_powerset.mp hA hyA))
            · rcases mem_insert.mp hyR with rfl | hyR'
              · exact mem_union_left _ (mem_insert_self y T)
              · exact mem_union_right _ hyR'
          have hA2 : A ∪ R ⊆ D := by
            intro y hy
            apply hTR
            rcases mem_union.mp hy with hyA | hyR
            · exact mem_union_left _ (mem_insert_of_mem (mem_powerset.mp hA hyA))
            · exact mem_union_right _ hyR
          have ⟨h10, h11⟩ := hf _ hA1
          have ⟨h20, h21⟩ := hf _ hA2
          rw [abs_le]
          constructor <;> linarith
    _ = (2 : ℝ) ^ T.card := by
          simp [Finset.card_powerset]

/-- Exact formula for `suffixDiff` of the product function `A ↦ (1 - p)^{|A|}`. -/
lemma suffixDiff_prod (p : ℝ) {T R : Finset ι} (hdisj : Disjoint T R) :
    suffixDiff (fun A => (1 - p) ^ A.card) T R = (-p) ^ T.card * (1 - p) ^ R.card := by
  unfold suffixDiff
  have hcard : ∀ A ∈ T.powerset, (A ∪ R).card = A.card + R.card := fun A hA =>
    card_union_of_disjoint (Disjoint.mono_left (mem_powerset.mp hA) hdisj)
  calc
    ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T.card - A.card) * (1 - p) ^ (A ∪ R).card
        = ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T.card - A.card) * ((1 - p) ^ A.card * (1 - p) ^ R.card) := by
          refine sum_congr rfl fun A hA => ?_
          rw [hcard A hA, pow_add]
    _ = (∑ A ∈ T.powerset, (1 - p) ^ A.card * (-1 : ℝ) ^ (T.card - A.card)) * (1 - p) ^ R.card := by
          rw [sum_mul]
          refine sum_congr rfl fun A _ => by ring
    _ = ((1 - p) + (-1 : ℝ)) ^ T.card * (1 - p) ^ R.card := by
          congr 1
          rw [add_pow, Finset.sum_powerset_apply_card (f := fun k => (1 - p) ^ k * (-1 : ℝ) ^ (T.card - k))]
          refine sum_congr rfl fun m _ => by rw [nsmul_eq_mul]; ring
    _ = (-p) ^ T.card * (1 - p) ^ R.card := by
          ring_nf

lemma ieDiff_prod (p : ℝ) (T : Finset ι) :
    ieDiff (fun A => (1 - p) ^ A.card) T = (-p) ^ T.card := by
  have h := suffixDiff_prod (ι := ι) p (T := T) (R := ∅) (disjoint_empty_right T)
  simpa [suffixDiff_empty_right] using h

/-- Abstract inductive matroid-stopped inclusion–exclusion bound. -/
lemma stopped_sieve_induction (v : ι → V) (f : Finset ι → ℝ) (B : Finset ι → ℝ)
    (P R : Finset ι) (hdisj : Disjoint P R)
    (hB_nonneg : ∀ T, 0 ≤ B T)
    (hstop : ∀ T ⊆ P ∪ R, ∀ R' ⊆ R, ∀ x ∈ R,
      x ∉ T → x ∉ R' → Disjoint T R' → IsIndep (K := K) v T →
      v x ∈ Submodule.span K (v '' (T : Set ι)) →
      |suffixDiff f (insert x T) R'| ≤ B T) :
    |(∑ T ∈ P.powerset.filter (IsIndep (K := K) v), suffixDiff f T R) -
      (∑ T ∈ (P ∪ R).powerset.filter (IsIndep (K := K) v), ieDiff f T)| ≤
    ∑ T ∈ (P ∪ R).powerset.filter (IsIndep (K := K) v), B T * (depCount (K := K) v R T : ℝ) := by
  induction R using Finset.induction_on generalizing P with
  | empty =>
    simp [suffixDiff_empty_right, depCount]
  | @insert x R' hxR' ih =>
    have hxP : x ∉ P := fun h => (disjoint_left.mp hdisj) h (mem_insert_self x R')
    have hdisj' : Disjoint (insert x P) R' := by
      rw [disjoint_insert_left]
      exact ⟨hxR', Disjoint.mono_right (subset_insert x R') hdisj⟩
    have hunion : insert x P ∪ R' = P ∪ insert x R' := by
      ext y; simp [or_left_comm, or_comm]
    have hexp :
        ∑ T ∈ P.powerset.filter (IsIndep (K := K) v), suffixDiff f T (insert x R') =
        (∑ T ∈ P.powerset.filter (IsIndep (K := K) v), suffixDiff f T R') +
        (∑ T ∈ P.powerset.filter (IsIndep (K := K) v), suffixDiff f (insert x T) R') := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun T hT => ?_
      have hxT : x ∉ T := fun h => hxP (mem_powerset.mp (mem_filter.mp hT).1 h)
      exact suffixDiff_insert_right f hxT
    have hsplit :
        ∑ T ∈ P.powerset.filter (IsIndep (K := K) v), suffixDiff f (insert x T) R' =
        (∑ T ∈ (P.powerset.filter (IsIndep (K := K) v)).filter (fun T => IsIndep (K := K) v (insert x T)),
            suffixDiff f (insert x T) R') +
        (∑ T ∈ (P.powerset.filter (IsIndep (K := K) v)).filter (fun T => ¬ IsIndep (K := K) v (insert x T)),
            suffixDiff f (insert x T) R') := by
      rw [sum_filter_add_sum_filter_not]
    have hcombine :
        (∑ T ∈ P.powerset.filter (IsIndep (K := K) v), suffixDiff f T R') +
        (∑ T ∈ (P.powerset.filter (IsIndep (K := K) v)).filter (fun T => IsIndep (K := K) v (insert x T)),
            suffixDiff f (insert x T) R') =
        ∑ T ∈ (insert x P).powerset.filter (IsIndep (K := K) v), suffixDiff f T R' := by
      rw [powerset_insert, filter_union, sum_union]
      · congr 1
        rw [filter_image, sum_image]
        · refine sum_congr ?_ (fun _ _ => rfl)
          ext T
          simp only [mem_filter, mem_powerset]
          constructor
          · rintro ⟨⟨hTP, _⟩, hix⟩
            exact ⟨hTP, hix⟩
          · rintro ⟨hTP, hix⟩
            have hTsub : IsIndep (K := K) v T := by
              unfold IsIndep at hix ⊢
              exact hix.comp (fun t : ↥T => (⟨t.1, mem_insert_of_mem t.2⟩ : ↥(insert x T)))
                (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
            exact ⟨⟨hTP, hTsub⟩, hix⟩
        · intro A₁ hA₁ A₂ hA₂ heq
          have hx1 : x ∉ A₁ := fun h => hxP (mem_powerset.mp (mem_filter.mp hA₁).1 h)
          have hx2 : x ∉ A₂ := fun h => hxP (mem_powerset.mp (mem_filter.mp hA₂).1 h)
          have := congrArg (fun S => S.erase x) heq
          simpa [erase_insert hx1, erase_insert hx2] using this
      · rw [disjoint_left]
        intro T hT1 hT2
        have hT1' := (mem_filter.mp hT1).1
        have hT2' := (mem_filter.mp hT2).1
        rcases mem_image.mp hT2' with ⟨A, _, rfl⟩
        exact hxP (mem_powerset.mp hT1' (mem_insert_self x A))
    have hIH := ih (insert x P) hdisj' (by
      intro T hT R'' hR'' y hy hyT hyR'' hTR'' hTind hyv
      exact hstop T (hunion ▸ hT) R'' (hR''.trans (subset_insert x R')) y
        (mem_insert_of_mem hy) hyT hyR'' hTR'' hTind hyv)
    rw [hunion] at hIH
    have hstop_step :
        |∑ T ∈ (P.powerset.filter (IsIndep (K := K) v)).filter
            (fun T => ¬ IsIndep (K := K) v (insert x T)), suffixDiff f (insert x T) R'| ≤
        ∑ T ∈ (P.powerset.filter (IsIndep (K := K) v)).filter
            (fun T => ¬ IsIndep (K := K) v (insert x T)), B T := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T hT => ?_)
      have hT1 := mem_filter.mp hT
      have hT0 := mem_filter.mp hT1.1
      have hTP : T ⊆ P := mem_powerset.mp hT0.1
      have hTind : IsIndep (K := K) v T := hT0.2
      have hxT : x ∉ T := fun h => hxP (hTP h)
      have hvx : v x ∈ Submodule.span K (v '' (T : Set ι)) := by
        by_contra hnot
        exact hT1.2 ((isIndep_insert_iff (K := K) hxT hTind).mpr hnot)
      have hTR' : Disjoint T R' :=
        Disjoint.mono_left hTP (Disjoint.mono_right (subset_insert x R') hdisj)
      exact hstop T (hTP.trans subset_union_left) R' (subset_insert x R') x
        (mem_insert_self x R') hxT hxR' hTR' hTind hvx
    have hcomb_bound :
        (∑ T ∈ (P.powerset.filter (IsIndep (K := K) v)).filter
            (fun T => ¬ IsIndep (K := K) v (insert x T)), B T) +
        (∑ T ∈ (P ∪ insert x R').powerset.filter (IsIndep (K := K) v),
            B T * (depCount (K := K) v R' T : ℝ)) ≤
        ∑ T ∈ (P ∪ insert x R').powerset.filter (IsIndep (K := K) v),
            B T * (depCount (K := K) v (insert x R') T : ℝ) := by
      let S_all := (P ∪ insert x R').powerset.filter (IsIndep (K := K) v)
      let S_stop := (P.powerset.filter (IsIndep (K := K) v)).filter
          (fun T => ¬ IsIndep (K := K) v (insert x T))
      have hsub : S_stop ⊆ S_all := by
        intro T hT
        have hT0 := mem_filter.mp (mem_filter.mp hT).1
        exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hT0.1).trans subset_union_left), hT0.2⟩
      have hrew : ∑ T ∈ S_stop, B T = ∑ T ∈ S_all, if T ∈ S_stop then B T else 0 := by
        rw [← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext T; simp only [mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
      rw [hrew, ← sum_add_distrib]
      refine sum_le_sum fun T _ => ?_
      by_cases hTs : T ∈ S_stop
      · rw [if_pos hTs]
        have hT0 := mem_filter.mp (mem_filter.mp hTs).1
        have hTP : T ⊆ P := mem_powerset.mp hT0.1
        have hxT : x ∉ T := fun h => hxP (hTP h)
        have hvx : v x ∈ Submodule.span K (v '' (T : Set ι)) := by
          by_contra hnot
          exact (mem_filter.mp hTs).2 ((isIndep_insert_iff (K := K) hxT hT0.2).mpr hnot)
        have hdep : depCount (K := K) v (insert x R') T = depCount (K := K) v R' T + 1 := by
          unfold depCount
          have hset : ((insert x R') \ T).filter (fun y => v y ∈ Submodule.span K (v '' (T : Set ι))) =
              insert x ((R' \ T).filter (fun y => v y ∈ Submodule.span K (v '' (T : Set ι)))) := by
            ext y
            simp only [mem_filter, mem_sdiff, mem_insert]
            constructor
            · rintro ⟨⟨rfl | hyR', hyT⟩, hvy⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨hyR', hyT⟩, hvy⟩
            · rintro (rfl | ⟨⟨hyR', hyT⟩, hvy⟩)
              · exact ⟨⟨Or.inl rfl, hxT⟩, hvx⟩
              · exact ⟨⟨Or.inr hyR', hyT⟩, hvy⟩
          rw [hset, card_insert_of_notMem]
          simp [hxR']
        rw [hdep, Nat.cast_add, Nat.cast_one]
        linarith
      · rw [if_neg hTs, zero_add]
        have hle : depCount (K := K) v R' T ≤ depCount (K := K) v (insert x R') T := by
          unfold depCount
          refine card_le_card (filter_subset_filter _ ?_)
          exact sdiff_subset_sdiff (subset_insert x R') Subset.rfl
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (hB_nonneg T)
    have hdiff_eq :
        (∑ T ∈ P.powerset.filter (IsIndep (K := K) v), suffixDiff f T (insert x R')) -
        (∑ T ∈ (P ∪ insert x R').powerset.filter (IsIndep (K := K) v), ieDiff f T) =
        ((∑ T ∈ (insert x P).powerset.filter (IsIndep (K := K) v), suffixDiff f T R') -
          (∑ T ∈ (P ∪ insert x R').powerset.filter (IsIndep (K := K) v), ieDiff f T)) +
        (∑ T ∈ (P.powerset.filter (IsIndep (K := K) v)).filter
            (fun T => ¬ IsIndep (K := K) v (insert x T)), suffixDiff f (insert x T) R') := by
      rw [hexp, hsplit, ← add_assoc, hcombine]
      ring
    rw [hdiff_eq]
    calc
      |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ (∑ T ∈ (P ∪ insert x R').powerset.filter (IsIndep (K := K) v),
            B T * (depCount (K := K) v R' T : ℝ)) +
          (∑ T ∈ (P.powerset.filter (IsIndep (K := K) v)).filter
            (fun T => ¬ IsIndep (K := K) v (insert x T)), B T) := add_le_add hIH hstop_step
      _ ≤ ∑ T ∈ (P ∪ insert x R').powerset.filter (IsIndep (K := K) v),
            B T * (depCount (K := K) v (insert x R') T : ℝ) := by
          linarith [hcomb_bound]

/-- **Lemma 1 (eq:stopped-general):** Matroid-stopped inclusion–exclusion for any `[0, 1]`-valued
test function `f` on subsets of `D`. -/
theorem matroid_stopped_ie_general (v : ι → V) (D : Finset ι) (f : Finset ι → ℝ)
    (hf : ∀ A ⊆ D, 0 ≤ f A ∧ f A ≤ 1) :
    |f D - ∑ T ∈ D.powerset.filter (IsIndep (K := K) v), ieDiff f T| ≤
    ∑ T ∈ D.powerset.filter (IsIndep (K := K) v), (2 : ℝ) ^ T.card * (depCount (K := K) v D T : ℝ) := by
  have h := stopped_sieve_induction (K := K) v f (fun T => (2 : ℝ) ^ T.card) ∅ D
    (disjoint_empty_left D) (fun T => by positivity) (by
      intro T hT R' hR' x hx hxT _ _ _ _
      rw [empty_union] at hT
      have hsub : insert x T ∪ R' ⊆ D := by
        intro y hy
        rcases mem_union.mp hy with hy1 | hy2
        · rcases mem_insert.mp hy1 with rfl | hyT
          · exact hx
          · exact hT hyT
        · exact hR' hy2
      exact abs_suffixDiff_insert_le_two_pow hxT hsub hf)
  have hL : ∑ T ∈ (∅ : Finset ι).powerset.filter (IsIndep (K := K) v), suffixDiff f T D = f D := by
    rw [powerset_empty, filter_singleton, if_pos (isIndep_empty (K := K) v), sum_singleton,
      suffixDiff_empty_left]
  rw [hL, empty_union] at h
  exact h

/-- **Lemma 1 (eq:stopped-product):** Matroid-stopped inclusion–exclusion for the product test
function `f(A) = (1 - p)^{|A|}` with `p ∈ [0, 1]`. -/
theorem matroid_stopped_ie_product (v : ι → V) (D : Finset ι) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |(1 - p) ^ D.card - ∑ T ∈ D.powerset.filter (IsIndep (K := K) v), (-p) ^ T.card| ≤
    ∑ T ∈ D.powerset.filter (IsIndep (K := K) v), p ^ (T.card + 1) * (depCount (K := K) v D T : ℝ) := by
  have h := stopped_sieve_induction (K := K) v (fun A => (1 - p) ^ A.card)
    (fun T => p ^ (T.card + 1)) ∅ D (disjoint_empty_left D) (fun T => by positivity) (by
      intro T _ R' _ x _ hxT hxR' hTR' _ _
      have hdisj : Disjoint (insert x T) R' := disjoint_insert_left.mpr ⟨hxR', hTR'⟩
      rw [suffixDiff_prod p hdisj, card_insert_of_notMem hxT, abs_mul, abs_pow, abs_neg,
        abs_of_nonneg hp0, abs_pow, abs_of_nonneg (by linarith)]
      have hle : (1 - p) ^ R'.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith [pow_nonneg hp0 (T.card + 1)])
  have hL : ∑ T ∈ (∅ : Finset ι).powerset.filter (IsIndep (K := K) v),
      suffixDiff (fun A => (1 - p) ^ A.card) T D = (1 - p) ^ D.card := by
    rw [powerset_empty, filter_singleton, if_pos (isIndep_empty (K := K) v), sum_singleton,
      suffixDiff_empty_left]
  have hR : ∑ T ∈ D.powerset.filter (IsIndep (K := K) v),
      ieDiff (fun A => (1 - p) ^ A.card) T =
      ∑ T ∈ D.powerset.filter (IsIndep (K := K) v), (-p) ^ T.card :=
    sum_congr rfl fun T _ => ieDiff_prod p T
  rw [hL, empty_union, hR] at h
  exact h

end Deterministic

section TwoModels

variable {K V ι Ω₁ Ω₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [DecidableEq ι] [Fintype ι] [Fintype Ω₁] [Fintype Ω₂]

/-- **Remark 1 (`rem:two-models`):** Two-model expectation comparison for finite probability spaces
when two random marked sets have identical marginal expectations of `Δ_T f` on every linearly
independent subset `T`. -/
theorem stopped_sieve_two_models
    (v : ι → V)
    (S₁ : Ω₁ → Finset ι) (w₁ : Ω₁ → ℝ) (hw₁ : ∀ ω, 0 ≤ w₁ ω)
    (S₂ : Ω₂ → Finset ι) (w₂ : Ω₂ → ℝ) (hw₂ : ∀ ω, 0 ≤ w₂ ω)
    (f₁ : Ω₁ → Finset ι → ℝ) (f₂ : Ω₂ → Finset ι → ℝ)
    (hf₁ : ∀ ω, ∀ A ⊆ S₁ ω, 0 ≤ f₁ ω A ∧ f₁ ω A ≤ 1)
    (hf₂ : ∀ ω, ∀ A ⊆ S₂ ω, 0 ≤ f₂ ω A ∧ f₂ ω A ≤ 1)
    (hmarg : ∀ T : Finset ι, IsIndep (K := K) v T →
      (∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then ieDiff (f₁ ω) T else 0)) =
      (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then ieDiff (f₂ ω) T else 0))) :
    |(∑ ω : Ω₁, w₁ ω * f₁ ω (S₁ ω)) - (∑ ω : Ω₂, w₂ ω * f₂ ω (S₂ ω))| ≤
    ∑ T ∈ (Finset.univ : Finset ι).powerset.filter (IsIndep (K := K) v),
      (2 : ℝ) ^ T.card *
        ((∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (depCount (K := K) v (S₁ ω) T : ℝ) else 0)) +
         (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (depCount (K := K) v (S₂ ω) T : ℝ) else 0))) := by
  let Ind := (Finset.univ : Finset ι).powerset.filter (IsIndep (K := K) v)
  have h1 : ∀ ω : Ω₁,
      ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v), ieDiff (f₁ ω) T =
      ∑ T ∈ Ind, if T ⊆ S₁ ω then ieDiff (f₁ ω) T else 0 := by
    intro ω
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext T; simp [Ind, and_comm]
  have h2 : ∀ ω : Ω₂,
      ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v), ieDiff (f₂ ω) T =
      ∑ T ∈ Ind, if T ⊆ S₂ ω then ieDiff (f₂ ω) T else 0 := by
    intro ω
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext T; simp [Ind, and_comm]
  have hmain_eq :
      (∑ ω : Ω₁, w₁ ω * ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v), ieDiff (f₁ ω) T) =
      (∑ ω : Ω₂, w₂ ω * ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v), ieDiff (f₂ ω) T) := by
    simp_rw [h1, h2, mul_sum]
    rw [sum_comm, sum_comm (s := Finset.univ)]
    refine sum_congr rfl fun T hT => hmarg T (mem_filter.mp hT).2
  have hsplit :
      (∑ ω : Ω₁, w₁ ω * f₁ ω (S₁ ω)) - (∑ ω : Ω₂, w₂ ω * f₂ ω (S₂ ω)) =
      (∑ ω : Ω₁, w₁ ω * (f₁ ω (S₁ ω) - ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v), ieDiff (f₁ ω) T)) -
      (∑ ω : Ω₂, w₂ ω * (f₂ ω (S₂ ω) - ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v), ieDiff (f₂ ω) T)) := by
    simp_rw [mul_sub, sum_sub_distrib]
    linarith [hmain_eq]
  rw [hsplit]
  have hb1 :
      |∑ ω : Ω₁, w₁ ω * (f₁ ω (S₁ ω) - ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v), ieDiff (f₁ ω) T)| ≤
      ∑ T ∈ Ind, (2 : ℝ) ^ T.card *
        (∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (depCount (K := K) v (S₁ ω) T : ℝ) else 0)) := by
    calc
      |_| ≤ ∑ ω : Ω₁, |w₁ ω * (f₁ ω (S₁ ω) - ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v), ieDiff (f₁ ω) T)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω : Ω₁, w₁ ω * ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v),
            (2 : ℝ) ^ T.card * (depCount (K := K) v (S₁ ω) T : ℝ) := by
        refine sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (hw₁ ω)]
        exact mul_le_mul_of_nonneg_left (matroid_stopped_ie_general (K := K) v (S₁ ω) (f₁ ω) (hf₁ ω)) (hw₁ ω)
      _ = ∑ ω : Ω₁, ∑ T ∈ Ind, w₁ ω * (if T ⊆ S₁ ω then (2 : ℝ) ^ T.card * (depCount (K := K) v (S₁ ω) T : ℝ) else 0) := by
        refine sum_congr rfl fun ω _ => ?_
        have hrew : ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v),
              (2 : ℝ) ^ T.card * (depCount (K := K) v (S₁ ω) T : ℝ) =
            ∑ T ∈ Ind, if T ⊆ S₁ ω then (2 : ℝ) ^ T.card * (depCount (K := K) v (S₁ ω) T : ℝ) else 0 := by
          rw [← sum_filter]
          refine sum_congr ?_ (fun _ _ => rfl)
          ext T; simp [Ind, and_comm]
        rw [hrew, mul_sum]
      _ = ∑ T ∈ Ind, (2 : ℝ) ^ T.card *
            (∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (depCount (K := K) v (S₁ ω) T : ℝ) else 0)) := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => by split_ifs <;> ring
  have hb2 :
      |∑ ω : Ω₂, w₂ ω * (f₂ ω (S₂ ω) - ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v), ieDiff (f₂ ω) T)| ≤
      ∑ T ∈ Ind, (2 : ℝ) ^ T.card *
        (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (depCount (K := K) v (S₂ ω) T : ℝ) else 0)) := by
    calc
      |_| ≤ ∑ ω : Ω₂, |w₂ ω * (f₂ ω (S₂ ω) - ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v), ieDiff (f₂ ω) T)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω : Ω₂, w₂ ω * ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v),
            (2 : ℝ) ^ T.card * (depCount (K := K) v (S₂ ω) T : ℝ) := by
        refine sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (hw₂ ω)]
        exact mul_le_mul_of_nonneg_left (matroid_stopped_ie_general (K := K) v (S₂ ω) (f₂ ω) (hf₂ ω)) (hw₂ ω)
      _ = ∑ ω : Ω₂, ∑ T ∈ Ind, w₂ ω * (if T ⊆ S₂ ω then (2 : ℝ) ^ T.card * (depCount (K := K) v (S₂ ω) T : ℝ) else 0) := by
        refine sum_congr rfl fun ω _ => ?_
        have hrew : ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v),
              (2 : ℝ) ^ T.card * (depCount (K := K) v (S₂ ω) T : ℝ) =
            ∑ T ∈ Ind, if T ⊆ S₂ ω then (2 : ℝ) ^ T.card * (depCount (K := K) v (S₂ ω) T : ℝ) else 0 := by
          rw [← sum_filter]
          refine sum_congr ?_ (fun _ _ => rfl)
          ext T; simp [Ind, and_comm]
        rw [hrew, mul_sum]
      _ = ∑ T ∈ Ind, (2 : ℝ) ^ T.card *
            (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (depCount (K := K) v (S₂ ω) T : ℝ) else 0)) := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => by split_ifs <;> ring
  calc
    |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ (∑ T ∈ Ind, (2 : ℝ) ^ T.card *
          (∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (depCount (K := K) v (S₁ ω) T : ℝ) else 0))) +
        (∑ T ∈ Ind, (2 : ℝ) ^ T.card *
          (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (depCount (K := K) v (S₂ ω) T : ℝ) else 0))) :=
      add_le_add hb1 hb2
    _ = ∑ T ∈ Ind, (2 : ℝ) ^ T.card *
          ((∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (depCount (K := K) v (S₁ ω) T : ℝ) else 0)) +
           (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (depCount (K := K) v (S₂ ω) T : ℝ) else 0))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun T _ => by ring

/-- **Remark 1 (`rem:two-models`), product form:** Two-model expectation comparison for
`f(S) = (1 - p)^{|S|}` with `p ∈ [0, 1]`. -/
theorem stopped_sieve_two_models_product
    (v : ι → V) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S₁ : Ω₁ → Finset ι) (w₁ : Ω₁ → ℝ) (hw₁ : ∀ ω, 0 ≤ w₁ ω)
    (S₂ : Ω₂ → Finset ι) (w₂ : Ω₂ → ℝ) (hw₂ : ∀ ω, 0 ≤ w₂ ω)
    (hmarg : ∀ T : Finset ι, IsIndep (K := K) v T →
      (∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (1 : ℝ) else 0)) =
      (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (1 : ℝ) else 0))) :
    |(∑ ω : Ω₁, w₁ ω * (1 - p) ^ (S₁ ω).card) - (∑ ω : Ω₂, w₂ ω * (1 - p) ^ (S₂ ω).card)| ≤
    ∑ T ∈ (Finset.univ : Finset ι).powerset.filter (IsIndep (K := K) v),
      p ^ (T.card + 1) *
        ((∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (depCount (K := K) v (S₁ ω) T : ℝ) else 0)) +
         (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (depCount (K := K) v (S₂ ω) T : ℝ) else 0))) := by
  let Ind := (Finset.univ : Finset ι).powerset.filter (IsIndep (K := K) v)
  have h1 : ∀ ω : Ω₁,
      ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v), (-p) ^ T.card =
      ∑ T ∈ Ind, if T ⊆ S₁ ω then (-p) ^ T.card else 0 := by
    intro ω; rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl); ext T; simp [Ind, and_comm]
  have h2 : ∀ ω : Ω₂,
      ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v), (-p) ^ T.card =
      ∑ T ∈ Ind, if T ⊆ S₂ ω then (-p) ^ T.card else 0 := by
    intro ω; rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl); ext T; simp [Ind, and_comm]
  have hmain_eq :
      (∑ ω : Ω₁, w₁ ω * ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v), (-p) ^ T.card) =
      (∑ ω : Ω₂, w₂ ω * ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v), (-p) ^ T.card) := by
    simp_rw [h1, h2, mul_sum]
    rw [sum_comm, sum_comm (s := Finset.univ)]
    refine sum_congr rfl fun T hT => ?_
    have hmul := congrArg ((-p) ^ T.card * ·) (hmarg T (mem_filter.mp hT).2)
    have hl : ∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (-p) ^ T.card else 0) =
        (-p) ^ T.card * ∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (1 : ℝ) else 0) := by
      rw [mul_sum]; refine sum_congr rfl fun ω _ => by split_ifs <;> ring
    have hr : ∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (-p) ^ T.card else 0) =
        (-p) ^ T.card * ∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (1 : ℝ) else 0) := by
      rw [mul_sum]; refine sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hl, hr, hmul]
  have hsplit :
      (∑ ω : Ω₁, w₁ ω * (1 - p) ^ (S₁ ω).card) - (∑ ω : Ω₂, w₂ ω * (1 - p) ^ (S₂ ω).card) =
      (∑ ω : Ω₁, w₁ ω * ((1 - p) ^ (S₁ ω).card - ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v), (-p) ^ T.card)) -
      (∑ ω : Ω₂, w₂ ω * ((1 - p) ^ (S₂ ω).card - ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v), (-p) ^ T.card)) := by
    simp_rw [mul_sub, sum_sub_distrib]
    linarith [hmain_eq]
  rw [hsplit]
  have hb1 :
      |∑ ω : Ω₁, w₁ ω * ((1 - p) ^ (S₁ ω).card - ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v), (-p) ^ T.card)| ≤
      ∑ T ∈ Ind, p ^ (T.card + 1) *
        (∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (depCount (K := K) v (S₁ ω) T : ℝ) else 0)) := by
    calc
      |_| ≤ ∑ ω : Ω₁, |w₁ ω * ((1 - p) ^ (S₁ ω).card - ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v), (-p) ^ T.card)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω : Ω₁, w₁ ω * ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v),
            p ^ (T.card + 1) * (depCount (K := K) v (S₁ ω) T : ℝ) := by
        refine sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (hw₁ ω)]
        exact mul_le_mul_of_nonneg_left (matroid_stopped_ie_product (K := K) v (S₁ ω) p hp0 hp1) (hw₁ ω)
      _ = ∑ ω : Ω₁, ∑ T ∈ Ind, w₁ ω * (if T ⊆ S₁ ω then p ^ (T.card + 1) * (depCount (K := K) v (S₁ ω) T : ℝ) else 0) := by
        refine sum_congr rfl fun ω _ => ?_
        have hrew : ∑ T ∈ (S₁ ω).powerset.filter (IsIndep (K := K) v),
              p ^ (T.card + 1) * (depCount (K := K) v (S₁ ω) T : ℝ) =
            ∑ T ∈ Ind, if T ⊆ S₁ ω then p ^ (T.card + 1) * (depCount (K := K) v (S₁ ω) T : ℝ) else 0 := by
          rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl); ext T; simp [Ind, and_comm]
        rw [hrew, mul_sum]
      _ = ∑ T ∈ Ind, p ^ (T.card + 1) *
            (∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (depCount (K := K) v (S₁ ω) T : ℝ) else 0)) := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => by split_ifs <;> ring
  have hb2 :
      |∑ ω : Ω₂, w₂ ω * ((1 - p) ^ (S₂ ω).card - ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v), (-p) ^ T.card)| ≤
      ∑ T ∈ Ind, p ^ (T.card + 1) *
        (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (depCount (K := K) v (S₂ ω) T : ℝ) else 0)) := by
    calc
      |_| ≤ ∑ ω : Ω₂, |w₂ ω * ((1 - p) ^ (S₂ ω).card - ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v), (-p) ^ T.card)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω : Ω₂, w₂ ω * ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v),
            p ^ (T.card + 1) * (depCount (K := K) v (S₂ ω) T : ℝ) := by
        refine sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (hw₂ ω)]
        exact mul_le_mul_of_nonneg_left (matroid_stopped_ie_product (K := K) v (S₂ ω) p hp0 hp1) (hw₂ ω)
      _ = ∑ ω : Ω₂, ∑ T ∈ Ind, w₂ ω * (if T ⊆ S₂ ω then p ^ (T.card + 1) * (depCount (K := K) v (S₂ ω) T : ℝ) else 0) := by
        refine sum_congr rfl fun ω _ => ?_
        have hrew : ∑ T ∈ (S₂ ω).powerset.filter (IsIndep (K := K) v),
              p ^ (T.card + 1) * (depCount (K := K) v (S₂ ω) T : ℝ) =
            ∑ T ∈ Ind, if T ⊆ S₂ ω then p ^ (T.card + 1) * (depCount (K := K) v (S₂ ω) T : ℝ) else 0 := by
          rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl); ext T; simp [Ind, and_comm]
        rw [hrew, mul_sum]
      _ = ∑ T ∈ Ind, p ^ (T.card + 1) *
            (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (depCount (K := K) v (S₂ ω) T : ℝ) else 0)) := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => by split_ifs <;> ring
  calc
    |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ (∑ T ∈ Ind, p ^ (T.card + 1) *
          (∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (depCount (K := K) v (S₁ ω) T : ℝ) else 0))) +
        (∑ T ∈ Ind, p ^ (T.card + 1) *
          (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (depCount (K := K) v (S₂ ω) T : ℝ) else 0))) :=
      add_le_add hb1 hb2
    _ = ∑ T ∈ Ind, p ^ (T.card + 1) *
          ((∑ ω : Ω₁, w₁ ω * (if T ⊆ S₁ ω then (depCount (K := K) v (S₁ ω) T : ℝ) else 0)) +
           (∑ ω : Ω₂, w₂ ω * (if T ⊆ S₂ ω then (depCount (K := K) v (S₂ ω) T : ℝ) else 0))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun T _ => by ring

end TwoModels

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve
