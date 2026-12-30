import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.Basic
import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.NumberTheory
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Section III: Universal Lifted Affine-Geometry PIR Codes (Theorem 1 & Corollary 1)

Formalizes:
- Theorem 1 (`thm:lifted-ag`): Explicit systematic binary `(q + 2)`-server PIR codes of redundancy
  `r = q^d * m + 1` for every prime power `q ≥ 3`, `d ≥ 1`, and admissible modulus `m ≥ 1`, with
  singleton recovery, `q` single-parity recoveries, and one global-parity recovery; plus the
  asymptotic `limsup` upper bounds for `k = q + 2` (all prime powers `q ≥ 3`) and `k = q + 3`
  (odd prime powers `q ≥ 3`).
- Corollary 1 (`cor:k5-finite`): Explicit finite-sample bound for `k ∈ {5, 6}`:
  `r_PIR(s, 5) ≤ √(6s) + (6 + 3√6/4) s^(1/4) + 1` and `r_PIR(s, 6) = r_PIR(s, 5) + 1`.
-/

open Finset BigOperators
open scoped Classical

namespace InfoTheory.PaperProofs.LiftedAffinePirCodes

/-- Systematic binary `(q + 2)`-server PIR code property with singleton recovery plus `q`
single-parity recoveries (used in both Theorem 1 and Theorem 2). -/
def HasSingletonAndSingleParities {s r : ℕ} (P : Matrix (Fin s) (Fin r) (ZMod 2)) (q : ℕ) : Prop :=
  ∀ i : Fin s, ∃ (j : Fin q ↪ Fin r) (S : Fin q → Finset (Fin s)),
    (∀ a : Fin q, i ∉ S a) ∧
    Pairwise (fun a b => Disjoint (S a) (S b)) ∧
    ∀ a : Fin q, colVec P (j a) + ∑ ℓ ∈ S a, Pi.single ℓ (1 : ZMod 2) = Pi.single i 1

/-- Systematic generator matrix `[I_s | P]` of size `s × (s + r)`. -/
def sysMatrix {s r : ℕ} (P : Matrix (Fin s) (Fin r) (ZMod 2)) :
    Matrix (Fin s) (Fin (s + r)) (ZMod 2) :=
  Matrix.of fun i c =>
    if h : c.val < s then (if i.val = c.val then 1 else 0)
    else P i ⟨c.val - s, by omega⟩

/-- Joint recovery-set property (Remark~\ref{rem:joint}): for every message bit `i`, there are
`q + 2` pairwise disjoint recovery sets `R : Fin (q + 2) → Finset (Fin (s + r))` for
`sysMatrix P` such that `R 0` is the singleton systematic column `{i}`, each `R (a + 1)`
(`a : Fin q`) contains exactly one parity column (`s ≤ c.val`), and `R (q + 1)` contains a
parity column that is the all-ones vector. -/
def HasJointSingleParitiesAndGlobal {s r : ℕ} (P : Matrix (Fin s) (Fin r) (ZMod 2)) (q : ℕ) : Prop :=
  ∀ i : Fin s, ∃ R : Fin (q + 2) → Finset (Fin (s + r)),
    Pairwise (fun a b => Disjoint (R a) (R b)) ∧
    (∀ a : Fin (q + 2), ∑ c ∈ R a, colVec (sysMatrix P) c = Pi.single i 1) ∧
    R ⟨0, by omega⟩ = {⟨i.val, by omega⟩} ∧
    (∀ a : Fin q, ((R ⟨a.val + 1, by omega⟩).filter (fun c => s ≤ c.val)).card = 1) ∧
    (∃ c ∈ R ⟨q + 1, by omega⟩, s ≤ c.val ∧ colVec (sysMatrix P) c = fun _ => 1)

lemma HasJointSingleParitiesAndGlobal.isPirCode {s r q : ℕ}
    {P : Matrix (Fin s) (Fin r) (ZMod 2)} (h : HasJointSingleParitiesAndGlobal P q) :
    IsPirCode s (s + r) (q + 2) (sysMatrix P) := by
  intro i
  rcases h i with ⟨R, hdisj, hsum, _, _, _⟩
  exact ⟨R, hdisj, hsum⟩

lemma HasJointSingleParitiesAndGlobal.hasSingletonAndSingleParities {s r q : ℕ}
    {P : Matrix (Fin s) (Fin r) (ZMod 2)} (h : HasJointSingleParitiesAndGlobal P q) :
    HasSingletonAndSingleParities P q := by
  intro i
  rcases h i with ⟨R, hdisj, hsum, hR0, hpar1, _⟩
  have hex_c : ∀ a : Fin q, ∃ c : Fin (s + r),
      (R ⟨a.val + 1, by omega⟩).filter (fun c => s ≤ c.val) = {c} := fun a =>
    Finset.card_eq_one.mp (hpar1 a)
  choose cOf hcOf using hex_c
  have hcOf_mem : ∀ a : Fin q, cOf a ∈ R ⟨a.val + 1, by omega⟩ ∧ s ≤ (cOf a).val := by
    intro a
    have hm : cOf a ∈ (R ⟨a.val + 1, by omega⟩).filter (fun c => s ≤ c.val) := by
      rw [hcOf a]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp hm
  let jMap : Fin q ↪ Fin r :=
    ⟨fun a => ⟨(cOf a).val - s, by have := (cOf a).isLt; have := (hcOf_mem a).2; omega⟩,
      fun a b hab => by
        have hval : (cOf a).val - s = (cOf b).val - s := congrArg Fin.val hab
        have hce : cOf a = cOf b := Fin.ext (by
          have ha := (hcOf_mem a).2; have hb := (hcOf_mem b).2; omega)
        by_contra hne
        have hne' : (⟨a.val + 1, by omega⟩ : Fin (q + 2)) ≠ ⟨b.val + 1, by omega⟩ := fun heq =>
          hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        exact Finset.disjoint_left.mp (hdisj hne') (hcOf_mem a).1 (hce ▸ (hcOf_mem b).1)⟩
  let SMap : Fin q → Finset (Fin s) := fun a =>
    Finset.univ.filter fun ℓ : Fin s => (⟨ℓ.val, by omega⟩ : Fin (s + r)) ∈ R ⟨a.val + 1, by omega⟩
  refine ⟨jMap, SMap, ?_, ?_, ?_⟩
  · intro a hi
    have hmem : (⟨i.val, by omega⟩ : Fin (s + r)) ∈ R ⟨a.val + 1, by omega⟩ :=
      (Finset.mem_filter.mp hi).2
    have hmem0 : (⟨i.val, by omega⟩ : Fin (s + r)) ∈ R ⟨0, by omega⟩ := by
      rw [hR0]; exact Finset.mem_singleton_self _
    have hne : (⟨0, by omega⟩ : Fin (q + 2)) ≠ ⟨a.val + 1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    exact Finset.disjoint_left.mp (hdisj hne) hmem0 hmem
  · intro a b hab
    rw [Finset.disjoint_left]
    intro ℓ ha hb
    have hne' : (⟨a.val + 1, by omega⟩ : Fin (q + 2)) ≠ ⟨b.val + 1, by omega⟩ := fun heq =>
      hab (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    exact Finset.disjoint_left.mp (hdisj hne') (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  · intro a
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := R ⟨a.val + 1, by omega⟩)
      (p := fun c : Fin (s + r) => s ≤ c.val) (f := fun c => colVec (sysMatrix P) c)
    rw [hsum ⟨a.val + 1, by omega⟩, hcOf a, Finset.sum_singleton] at hsplit
    have hpar_col : colVec (sysMatrix P) (cOf a) = colVec P (jMap a) := by
      ext ℓ
      have hge : ¬ (cOf a).val < s := by have := (hcOf_mem a).2; omega
      simp [colVec, sysMatrix, jMap, hge]
      rfl
    have hsys_sum : ∑ c ∈ (R ⟨a.val + 1, by omega⟩).filter (fun c : Fin (s + r) => ¬ s ≤ c.val),
        colVec (sysMatrix P) c = ∑ ℓ ∈ SMap a, Pi.single ℓ (1 : ZMod 2) := by
      refine Finset.sum_bij (fun c hc => ⟨c.val, by
          have := (Finset.mem_filter.mp hc).2; omega⟩) ?_ ?_ ?_ ?_
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcR, _⟩
        simp only [SMap, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcR
      · intro c₁ _ c₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro ℓ hℓ
        have hmem : (⟨ℓ.val, by omega⟩ : Fin (s + r)) ∈ R ⟨a.val + 1, by omega⟩ :=
          (Finset.mem_filter.mp hℓ).2
        refine ⟨⟨ℓ.val, by omega⟩, Finset.mem_filter.mpr ⟨hmem, by dsimp; omega⟩, Fin.ext rfl⟩
      · intro c hc
        have hlt : c.val < s := by have := (Finset.mem_filter.mp hc).2; omega
        ext ℓ
        simp only [colVec, sysMatrix, Matrix.of_apply, hlt, ↓reduceDIte, Pi.single_apply]
        by_cases hℓ : ℓ = ⟨c.val, hlt⟩
        · subst hℓ; simp
        · have hne : ℓ.val ≠ c.val := fun hv => hℓ (Fin.ext hv)
          simp [hℓ, hne]
    rw [hpar_col, hsys_sum] at hsplit
    exact hsplit

/-- The maximum number of blocks `s_max(q, d, m) = q^d (q^d - 1) / (q (q - 1)) * m^2`. -/
def sMax (q d m : ℕ) : ℕ :=
  (q ^ d * (q ^ d - 1)) / (q * (q - 1)) * m ^ 2

/-! ### Affine lines in `AG(d, q)` -/

section AffineLines

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The affine line through `b` in direction `u ≠ 0` in `Fin d → F`. -/
def affineLine {d : ℕ} (b u : Fin d → F) : Finset (Fin d → F) :=
  Finset.univ.image (fun t : F => b + t • u)

/-- The finite set of all affine lines in `AG(d, F)`. -/
def allAffineLines (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    Finset (Finset (Fin d → F)) :=
  (Finset.univ ×ˢ (Finset.univ.erase (0 : Fin d → F))).image (fun p => affineLine p.1 p.2)

lemma card_affineLine {d : ℕ} (b u : Fin d → F) (hu : u ≠ 0) :
    (affineLine b u).card = Fintype.card F := by
  unfold affineLine
  rw [Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro t₁ t₂ h
    have hsub : (t₁ - t₂) • u = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (add_left_cancel h)
    rcases smul_eq_zero.mp hsub with ht | hu0
    · exact sub_eq_zero.mp ht
    · exact absurd hu0 hu

lemma affineLine_eq_of_mem_mem {d : ℕ} {b u v₁ v₂ : Fin d → F} (hu : u ≠ 0)
    (hne : v₁ ≠ v₂) (h₁ : v₁ ∈ affineLine b u) (h₂ : v₂ ∈ affineLine b u) :
    affineLine b u = affineLine v₁ (v₂ - v₁) := by
  simp only [affineLine, Finset.mem_image, Finset.mem_univ, true_and] at h₁ h₂
  rcases h₁ with ⟨t₁, rfl⟩
  rcases h₂ with ⟨t₂, rfl⟩
  have ht : t₂ - t₁ ≠ 0 := by
    intro h0
    apply hne
    have : t₁ = t₂ := (sub_eq_zero.mp h0).symm
    rw [this]
  ext x
  simp only [affineLine, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t - t₁) * (t₂ - t₁)⁻¹, ?_⟩
    have hsub : b + t₂ • u - (b + t₁ • u) = (t₂ - t₁) • u := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
    rw [hsub, smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one, add_assoc, ← add_smul]
    congr 2
    ring
  · rintro ⟨s, rfl⟩
    refine ⟨t₁ + s * (t₂ - t₁), ?_⟩
    have hsub : b + t₂ • u - (b + t₁ • u) = (t₂ - t₁) • u := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
    rw [hsub, smul_smul, add_assoc, ← add_smul]

lemma exists_unique_affineLine {d : ℕ} {v₁ v₂ : Fin d → F} (hne : v₁ ≠ v₂) :
    ∃! L ∈ allAffineLines F d, v₁ ∈ L ∧ v₂ ∈ L := by
  refine ⟨affineLine v₁ (v₂ - v₁), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [allAffineLines, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        Finset.mem_erase, true_and]
      exact ⟨(v₁, v₂ - v₁), ⟨sub_ne_zero.mpr hne.symm, trivial⟩, rfl⟩
    · simp only [affineLine, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨0, by simp⟩
    · simp only [affineLine, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨1, by simp⟩
  · rintro L ⟨hL, hv₁, hv₂⟩
    simp only [allAffineLines, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_erase, true_and] at hL
    rcases hL with ⟨⟨b, u⟩, hu, rfl⟩
    exact affineLine_eq_of_mem_mem hu.1 hne hv₁ hv₂

lemma card_allAffineLines (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    (allAffineLines F d).card * (Fintype.card F * (Fintype.card F - 1)) =
      Fintype.card F ^ d * (Fintype.card F ^ d - 1) := by
  let pairs : Finset ((Fin d → F) × (Fin d → F)) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hpairs_card : pairs.card = Fintype.card F ^ d * (Fintype.card F ^ d - 1) := by
    have h1 : pairs.card = (Finset.univ : Finset (Fin d → F)).sum
        (fun v₁ => (Finset.univ.erase v₁).card) := by
      have hbi : pairs = Finset.univ.biUnion (fun v₁ => (Finset.univ.erase v₁).map
          ⟨fun v₂ => (v₁, v₂), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨v₁, v₂⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk]
        constructor
        · intro hne; exact ⟨v₁, v₂, ⟨hne.symm, trivial⟩, rfl⟩
        · rintro ⟨a, b, hba, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hba.1.symm
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v₁ _ => Finset.card_map _
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hxa hxb
        rcases hxa with ⟨_, _, rfl⟩
        rcases hxb with ⟨_, _, heq⟩
        exact hab (Prod.mk.inj heq).1.symm
    rw [h1]
    have hcard_fn : Fintype.card (Fin d → F) = Fintype.card F ^ d := by
      simp [Fintype.card_pi]
    simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_fn,
      Finset.sum_const, smul_eq_mul]
  have hbi2 : pairs = (allAffineLines F d).biUnion
      (fun L => (L ×ˢ L).filter (fun p => p.1 ≠ p.2)) := by
    ext ⟨v₁, v₂⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product]
    constructor
    · intro hne
      rcases exists_unique_affineLine hne with ⟨L, ⟨hL, hv₁, hv₂⟩, _⟩
      exact ⟨L, hL, ⟨hv₁, hv₂⟩, hne⟩
    · rintro ⟨_, _, _, hne⟩
      exact hne
  have hdisj : Set.PairwiseDisjoint (allAffineLines F d : Set (Finset (Fin d → F)))
      (fun L => (L ×ˢ L).filter (fun p => p.1 ≠ p.2)) := by
    intro L₁ hL₁ L₂ hL₂ hne_L
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨v₁, v₂⟩ h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
    rcases exists_unique_affineLine h₁.2 with ⟨L, _, huniq⟩
    have e1 := huniq L₁ ⟨hL₁, h₁.1.1, h₁.1.2⟩
    have e2 := huniq L₂ ⟨hL₂, h₂.1.1, h₂.1.2⟩
    exact hne_L (e1.trans e2.symm)
  have hcard_L : ∀ L ∈ allAffineLines F d,
      ((L ×ˢ L).filter (fun p => p.1 ≠ p.2)).card = Fintype.card F * (Fintype.card F - 1) := by
    intro L hL
    simp only [allAffineLines, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_erase, true_and] at hL
    rcases hL with ⟨⟨b, u⟩, hu, rfl⟩
    have hLcard := card_affineLine b u hu.1
    have hdiag : ((affineLine b u ×ˢ affineLine b u).filter (fun p => p.1 = p.2)).card =
        (affineLine b u).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ h
        have e1 := (Finset.mem_filter.mp hp₁).2
        have e2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (e1.symm.trans (h.trans e2))
      · intro x hx
        exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
    have htot := Finset.card_filter_add_card_filter_not
      (s := affineLine b u ×ˢ affineLine b u) (p := fun p => p.1 = p.2)
    rw [hdiag, Finset.card_product, hLcard] at htot
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    have hmul : Fintype.card F + Fintype.card F * (Fintype.card F - 1) =
        Fintype.card F * Fintype.card F := by
      cases hc : Fintype.card F with
      | zero => omega
      | succ n => simp [Nat.mul_succ]; ring
    have hnot : (affineLine b u ×ˢ affineLine b u).filter (fun p => ¬ p.1 = p.2) =
        (affineLine b u ×ˢ affineLine b u).filter (fun p => p.1 ≠ p.2) := rfl
    change Fintype.card F + ((affineLine b u ×ˢ affineLine b u).filter (fun p => p.1 ≠ p.2)).card =
      Fintype.card F * Fintype.card F at htot
    linarith
  rw [← hpairs_card, hbi2, Finset.card_biUnion hdisj]
  rw [Finset.sum_congr rfl hcard_L, Finset.sum_const, smul_eq_mul]

end AffineLines

/-! ### Finite construction of Theorem 1 -/

/-- Helper (joint form, Remark~\ref{rem:joint}): given a finite field `F` of cardinality `q ≥ 3`,
`d ≥ 1`, and an admissible `m ≥ 1`, construct a systematic binary `(q + 2)`-server PIR code of
dimension `s ≤ sMax q d m` and redundancy `r = q^d * m + 1` satisfying
`HasJointSingleParitiesAndGlobal P q`. -/
theorem lifted_ag_finite_field_joint {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q d m s : ℕ} (hq_card : Fintype.card F = q) (hq : 3 ≤ q) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≡ 1 [MOD q - 1])
    (hs1 : 1 ≤ s) (hs : s ≤ sMax q d m) :
    ∃ P : Matrix (Fin s) (Fin (q ^ d * m + 1)) (ZMod 2),
      HasJointSingleParitiesAndGlobal P q := by
  haveI : NeZero m := ⟨by omega⟩
  -- Step 1: Evaluation points `ξ : Fin q → ZMod m` and subgroup `μ` when `m > 1`.
  have hξ_exists : ∃ (ξ : Fin q → ZMod m) (ω : (ZMod m)ˣ),
      ξ ⟨0, by omega⟩ = 0 ∧
      (∀ j : Fin (q - 1), ξ ⟨j.val + 1, by omega⟩ = (ω : ZMod m) ^ j.val) ∧
      (1 < m → orderOf ω = q - 1 ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ q - 2 → IsUnit ((ω : ZMod m) ^ r - 1)) := by
    by_cases hm1 : m = 1
    · refine ⟨fun _ => 0, 1, rfl, ?_, fun h => absurd hm1 (by omega)⟩
      intro j
      haveI : Subsingleton (ZMod m) := by subst hm1; infer_instance
      exact Subsingleton.elim _ _
    · rcases lemma1_crt_omega hq (by omega : 1 < m) hprimes with ⟨ω, hord, hunit⟩
      let ξ : Fin q → ZMod m := fun j =>
        if h : j.val = 0 then 0 else (ω : ZMod m) ^ (j.val - 1)
      refine ⟨ξ, ω, by simp [ξ], ?_, fun _ => ⟨hord, hunit⟩⟩
      intro j
      simp [ξ]
  rcases hξ_exists with ⟨ξ, ω, hξ0, hξ_succ, hω_prop⟩
  -- Pairwise differences `ξ j₁ - ξ j₂` are units when `m > 1` and `j₁ ≠ j₂`.
  have hξ_diff_unit : ∀ (hm_gt : 1 < m) (j₁ j₂ : Fin q), j₁ ≠ j₂ →
      IsUnit (ξ j₁ - ξ j₂) := by
    intro hm_gt j₁ j₂ hne
    rcases hω_prop hm_gt with ⟨hord, hunit⟩
    have hdiff_lt : ∀ a b : Fin q, a.val < b.val → IsUnit (ξ b - ξ a) := by
      intro a b hab
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      by_cases ha0 : a.val = 0
      · have ha : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha, hξ0, sub_zero]
        have hb : b = ⟨(b.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hb, hξ_succ ⟨b.val - 1, by omega⟩]
        exact (ω ^ (b.val - 1)).isUnit
      · have ha : a = ⟨(a.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hb : b = ⟨(b.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ha, hb, hξ_succ ⟨a.val - 1, by omega⟩, hξ_succ ⟨b.val - 1, by omega⟩]
        have hpow_sub : (ω : ZMod m) ^ (b.val - 1) - (ω : ZMod m) ^ (a.val - 1) =
            (ω : ZMod m) ^ (a.val - 1) * ((ω : ZMod m) ^ (b.val - a.val) - 1) := by
          have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero ha0
          have hexp : a.val - 1 + (b.val - a.val) = b.val - 1 := by omega
          rw [mul_sub, mul_one, ← pow_add, hexp]
        rw [hpow_sub]
        exact ((ω ^ (a.val - 1)).isUnit).mul (hunit (b.val - a.val) (by omega) (by omega))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hu := hdiff_lt j₁ j₂ hlt
      have : ξ j₁ - ξ j₂ = -(ξ j₂ - ξ j₁) := by ring
      rw [this]
      exact hu.neg
    · exact hdiff_lt j₂ j₁ hgt
  -- Step 2: Canonical indexing of each affine line `L ∈ allAffineLines F d`.
  have hline_card : ∀ L : {L // L ∈ allAffineLines F d}, L.val.card = q := by
    intro ⟨L, hL⟩
    simp only [allAffineLines, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_erase, true_and] at hL
    rcases hL with ⟨⟨b, u⟩, hu, rfl⟩
    rw [card_affineLine b u hu.1, hq_card]
  let lineEnum : ∀ L : {L // L ∈ allAffineLines F d}, Fin q ≃ L.val := fun L =>
    (L.val.equivFinOfCardEq (hline_card L)).symm
  let vOf : ∀ L : {L // L ∈ allAffineLines F d}, Fin q → (Fin d → F) := fun L j =>
    (lineEnum L j).val
  have hvOf_inj : ∀ L, Function.Injective (vOf L) := fun L j₁ j₂ h =>
    (lineEnum L).injective (Subtype.ext h)
  have hvOf_mem : ∀ L j, vOf L j ∈ L.val := fun L j => (lineEnum L j).property
  have hvOf_surj : ∀ L v, v ∈ L.val → ∃ j : Fin q, vOf L j = v := fun L v hv =>
    ⟨(lineEnum L).symm ⟨v, hv⟩, by simp [vOf]⟩
  -- Vertex set `V = (Fin d → F) × ZMod m` and Block index set.
  let V := (Fin d → F) × ZMod m
  have hV_card : Fintype.card V = q ^ d * m := by
    simp [V, Fintype.card_prod, Fintype.card_pi, hq_card, ZMod.card]
  let BlockIdx := {L // L ∈ allAffineLines F d} × ZMod m × ZMod m
  have hBlockIdx_card : Fintype.card BlockIdx = sMax q d m := by
    have hlines := card_allAffineLines F d
    rw [hq_card] at hlines
    have hq_pos : 0 < q * (q - 1) := by
      have : 1 ≤ q - 1 := by omega
      exact Nat.mul_pos (by omega) this
    have hdiv : (allAffineLines F d).card = (q ^ d * (q ^ d - 1)) / (q * (q - 1)) := by
      rw [← hlines, Nat.mul_div_cancel _ hq_pos]
    simp only [BlockIdx, Fintype.card_prod, Fintype.card_coe, hdiv, ZMod.card, sMax]
    ring
  -- Block vertex set `blockSet B ⊆ V`.
  let blockSet : BlockIdx → Finset V := fun B =>
    Finset.univ.image (fun j : Fin q => (vOf B.1 j, B.2.1 * ξ j + B.2.2))
  -- Distinct blocks intersect in at most one vertex.
  have hblock_inter : ∀ B₁ B₂ : BlockIdx, B₁ ≠ B₂ →
      ∀ w₁ w₂ : V, w₁ ∈ blockSet B₁ → w₁ ∈ blockSet B₂ →
        w₂ ∈ blockSet B₁ → w₂ ∈ blockSet B₂ → w₁ = w₂ := by
    intro B₁ B₂ hne w₁ w₂ h11 h12 h21 h22
    by_contra hw_ne
    simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at h11 h12 h21 h22
    rcases h11 with ⟨j1, rfl⟩
    rcases h12 with ⟨j1', hj1'⟩
    rcases h21 with ⟨j2, rfl⟩
    rcases h22 with ⟨j2', hj2'⟩
    have hj_ne : j1 ≠ j2 := by
      intro heq; subst heq; exact hw_ne rfl
    have hv_ne : vOf B₁.1 j1 ≠ vOf B₁.1 j2 := fun h => hj_ne (hvOf_inj B₁.1 h)
    have hv1_eq : vOf B₂.1 j1' = vOf B₁.1 j1 := (Prod.mk.inj hj1').1
    have hv2_eq : vOf B₂.1 j2' = vOf B₁.1 j2 := (Prod.mk.inj hj2').1
    -- Both `B₁.1` and `B₂.1` contain `vOf B₁.1 j1` and `vOf B₁.1 j2`, so `B₁.1 = B₂.1`.
    rcases exists_unique_affineLine hv_ne with ⟨L, _, huniq⟩
    have hL1 : B₁.1.val = L := huniq B₁.1.val ⟨B₁.1.property, hvOf_mem B₁.1 j1, hvOf_mem B₁.1 j2⟩
    have hL2 : B₂.1.val = L := huniq B₂.1.val
      ⟨B₂.1.property, hv1_eq ▸ hvOf_mem B₂.1 j1', hv2_eq ▸ hvOf_mem B₂.1 j2'⟩
    have hL_eq : B₁.1 = B₂.1 := Subtype.ext (hL1.trans hL2.symm)
    have hj1_eq : j1' = j1 := hvOf_inj B₁.1 (by rw [← hL_eq] at hv1_eq; exact hv1_eq)
    have hj2_eq : j2' = j2 := hvOf_inj B₁.1 (by rw [← hL_eq] at hv2_eq; exact hv2_eq)
    subst hj1_eq; subst hj2_eq
    have ha1 : B₂.2.1 * ξ j1' + B₂.2.2 = B₁.2.1 * ξ j1' + B₁.2.2 := (Prod.mk.inj hj1').2
    have ha2 : B₂.2.1 * ξ j2' + B₂.2.2 = B₁.2.1 * ξ j2' + B₁.2.2 := (Prod.mk.inj hj2').2
    by_cases hm1 : m = 1
    · have : Subsingleton (ZMod m) := by subst hm1; infer_instance
      exact hne (Prod.ext hL_eq (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
    · have hm_gt : 1 < m := by omega
      have hdiff0 : (B₂.2.1 - B₁.2.1) * (ξ j1' - ξ j2') = 0 := by
        calc (B₂.2.1 - B₁.2.1) * (ξ j1' - ξ j2')
            = (B₂.2.1 * ξ j1' + B₂.2.2 - (B₁.2.1 * ξ j1' + B₁.2.2)) -
              (B₂.2.1 * ξ j2' + B₂.2.2 - (B₁.2.1 * ξ j2' + B₁.2.2)) := by ring
          _ = 0 - 0 := by rw [ha1, ha2, sub_self, sub_self]
          _ = 0 := by ring
      have hu := hξ_diff_unit hm_gt j1' j2' hj_ne
      rcases hu with ⟨u, hu_eq⟩
      have hα_sub : B₂.2.1 - B₁.2.1 = 0 := by
        have := congrArg (· * (u⁻¹ : (ZMod m)ˣ).val) hdiff0
        simp only [zero_mul, mul_assoc, ← hu_eq] at this
        have hmul1 : (u : ZMod m) * (u⁻¹ : (ZMod m)ˣ).val = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rwa [hmul1, mul_one] at this
      have hα_eq : B₁.2.1 = B₂.2.1 := (sub_eq_zero.mp hα_sub).symm
      have hβ_eq : B₁.2.2 = B₂.2.2 := (add_left_cancel (hα_eq ▸ ha1)).symm
      exact hne (Prod.ext hL_eq (Prod.ext hα_eq hβ_eq))
  -- Choose `s` distinct blocks `emb : Fin s ↪ BlockIdx`.
  have hle_card : Fintype.card (Fin s) ≤ Fintype.card BlockIdx := by
    rw [Fintype.card_fin, hBlockIdx_card]; exact hs
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle_card
  -- Index parity columns by `Option V ≃ Fin (q^d * m + 1)`.
  have hOpt_card : Fintype.card (Option V) = q ^ d * m + 1 := by
    rw [Fintype.card_option, hV_card]
  let parEquiv : Option V ≃ Fin (q ^ d * m + 1) := Fintype.equivFinOfCardEq hOpt_card
  -- Parity matrix `P : Matrix (Fin s) (Fin (q^d * m + 1)) (ZMod 2)`.
  let P : Matrix (Fin s) (Fin (q ^ d * m + 1)) (ZMod 2) :=
    Matrix.of fun i p =>
      match parEquiv.symm p with
      | none => 1
      | some w => if w ∈ blockSet (emb i) then 1 else 0
  refine ⟨P, ?_⟩
  · -- `HasJointSingleParitiesAndGlobal P q`.
    intro i
    let T := emb i
    -- Odd hitting set `C ⊆ V \ blockSet T` for all `U = emb i'` (`i' ≠ i`) meeting `T`.
    have hex_C : ∃ C : Finset V, Disjoint C (blockSet T) ∧
        ∀ i' : Fin s, i' ≠ i → (blockSet (emb i') ∩ blockSet T).Nonempty →
          Odd (blockSet (emb i') ∩ C).card := by
      -- Part 1: Vertices off `T.1.val` (`v ∉ T.1.val`).
      have hT_line := T.1.property
      simp only [allAffineLines, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        Finset.mem_erase, true_and] at hT_line
      rcases hT_line with ⟨⟨b, u₀⟩, hu₀, hTeq⟩
      let D : Submodule F (Fin d → F) := Submodule.span F {u₀}
      let Qspace := (Fin d → F) ⧸ D
      let qmk : (Fin d → F) →ₗ[F] Qspace := D.mkQ
      -- Equivalence relation on `Qspace`: `x ~ y ↔ ∃ c : Fˣ, c • x = y`.
      let raySetoid : Setoid Qspace :=
        { r := fun x y => ∃ c : Fˣ, c • x = y
          iseqv := ⟨fun x => ⟨1, one_smul _ _⟩,
            fun ⟨c, h⟩ => ⟨c⁻¹, by rw [← h, inv_smul_smul]⟩,
            fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₂ * c₁, by rw [mul_smul, h₁, h₂]⟩⟩ }
      let C_off : Finset V := Finset.univ.filter fun w =>
        w.1 ∉ T.1.val ∧ qmk (w.1 - b) = @Quotient.out _ raySetoid (Quotient.mk raySetoid (qmk (w.1 - b)))
      have hC_off_disj : Disjoint C_off (blockSet T) := by
        rw [Finset.disjoint_left]
        intro w hwC hwT
        have hnot : w.1 ∉ T.1.val := (Finset.mem_filter.mp hwC).2.1
        simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hwT
        rcases hwT with ⟨j, rfl⟩
        exact hnot (hvOf_mem T.1 j)
      have hC_off_hit : ∀ B : BlockIdx, B.1 ≠ T.1 → (blockSet B ∩ blockSet T).Nonempty →
          (blockSet B ∩ C_off).card = 1 := by
        intro B hB_ne hmeet
        rcases hmeet with ⟨w₀, hw₀⟩
        rcases Finset.mem_inter.mp hw₀ with ⟨hw₀B, hw₀T⟩
        have hv₀B : w₀.1 ∈ B.1.val := by
          simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hw₀B
          rcases hw₀B with ⟨j, rfl⟩; exact hvOf_mem B.1 j
        have hv₀T : w₀.1 ∈ T.1.val := by
          simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hw₀T
          rcases hw₀T with ⟨j, rfl⟩; exact hvOf_mem T.1 j
        -- Write `B.1.val = affineLine w₀.1 u'` for some `u' ∉ D`.
        have hB_line := B.1.property
        simp only [allAffineLines, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
          Finset.mem_erase, true_and] at hB_line
        rcases hB_line with ⟨⟨b', u'⟩, hu', hBeq⟩
        have hv₀_in_B : w₀.1 ∈ affineLine b' u' := by rwa [hBeq]
        have hB_other : ∃ v₁ ∈ B.1.val, v₁ ≠ w₀.1 := by
          have hcardB : B.1.val.card = q := hline_card B.1
          have hgt1 : 1 < B.1.val.card := by omega
          rcases Finset.one_lt_card.mp hgt1 with ⟨x, hx, y, hy, hxy⟩
          by_cases hxw : x = w₀.1
          · exact ⟨y, hy, fun h => hxy (hxw.trans h.symm)⟩
          · exact ⟨x, hx, hxw⟩
        rcases hB_other with ⟨v₁, hv₁B, hv₁ne⟩
        have hB_eq2 : B.1.val = affineLine w₀.1 (v₁ - w₀.1) := by
          rw [← hBeq]
          exact affineLine_eq_of_mem_mem hu'.1 hv₁ne.symm hv₀_in_B (by rwa [hBeq])
        let dir := v₁ - w₀.1
        have hdir_ne_D : dir ∉ D := by
          intro hmem
          rw [Submodule.mem_span_singleton] at hmem
          rcases hmem with ⟨c, hc⟩
          have hv₀_in_T : w₀.1 ∈ affineLine b u₀ := by rwa [hTeq]
          simp only [affineLine, Finset.mem_image, Finset.mem_univ, true_and] at hv₀_in_T
          rcases hv₀_in_T with ⟨t₀, ht₀⟩
          have hv₁_in_T : v₁ ∈ T.1.val := by
            rw [← hTeq]
            simp only [affineLine, Finset.mem_image, Finset.mem_univ, true_and]
            refine ⟨t₀ + c, ?_⟩
            rw [add_smul, ← add_assoc, ht₀, hc]
            simp [dir]
          rcases exists_unique_affineLine hv₁ne with ⟨L, _, huniq⟩
          have e1 := huniq B.1.val ⟨B.1.property, hv₁B, hv₀B⟩
          have e2 := huniq T.1.val ⟨T.1.property, hv₁_in_T, hv₀T⟩
          exact hB_ne (Subtype.ext (e1.trans e2.symm))
        have hqdir_ne : qmk dir ≠ 0 := by
          intro h0
          exact hdir_ne_D ((Submodule.Quotient.mk_eq_zero D).mp h0)
        have hq_v0 : qmk (w₀.1 - b) = 0 := by
          change Submodule.Quotient.mk (w₀.1 - b) = (0 : Qspace)
          rw [Submodule.Quotient.mk_eq_zero]
          have hv₀_in_T : w₀.1 ∈ affineLine b u₀ := by rwa [hTeq]
          simp only [affineLine, Finset.mem_image, Finset.mem_univ, true_and] at hv₀_in_T
          rcases hv₀_in_T with ⟨t₀, ht₀⟩
          rw [← ht₀, add_sub_cancel_left]
          exact Submodule.smul_mem D t₀ (Submodule.subset_span (Set.mem_singleton u₀))
        -- Unique `c₀ : Fˣ` such that `c₀ • qmk dir = Quotient.out (mk (qmk dir))`.
        have hout_rel : raySetoid.r (qmk dir) (@Quotient.out _ raySetoid (Quotient.mk raySetoid (qmk dir))) :=
          Quotient.exact (Quotient.out_eq (Quotient.mk raySetoid (qmk dir))).symm
        rcases hout_rel with ⟨c₀, hc₀⟩
        let v_star := w₀.1 + (c₀ : F) • dir
        have hv_star_mem : v_star ∈ B.1.val := by
          rw [hB_eq2]
          simp only [affineLine, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨(c₀ : F), rfl⟩
        rcases hvOf_surj B.1 v_star hv_star_mem with ⟨j_star, hj_star⟩
        let w_star : V := (vOf B.1 j_star, B.2.1 * ξ j_star + B.2.2)
        -- Show `blockSet B ∩ C_off = {w_star}`.
        suffices heq_sing : blockSet B ∩ C_off = {w_star} by
          rw [heq_sing, Finset.card_singleton]
        ext w
        simp only [Finset.mem_inter, Finset.mem_singleton, C_off, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hwB, hwNotT, hwRep⟩
          simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hwB
          rcases hwB with ⟨j, rfl⟩
          have hvj_B : vOf B.1 j ∈ affineLine w₀.1 dir := by
            rw [← hB_eq2]; exact hvOf_mem B.1 j
          simp only [affineLine, Finset.mem_image, Finset.mem_univ, true_and] at hvj_B
          rcases hvj_B with ⟨t, ht⟩
          have ht_ne : t ≠ 0 := by
            intro h0; subst h0; simp only [zero_smul, add_zero] at ht
            exact hwNotT (ht ▸ hv₀T)
          let ct : Fˣ := Units.mk0 t ht_ne
          have hq_val : qmk (vOf B.1 j - b) = ct • qmk dir := by
            rw [← ht, add_sub_right_comm, map_add, hq_v0, zero_add, map_smul]; rfl
          have hsame_class : Quotient.mk raySetoid (qmk (vOf B.1 j - b)) =
              Quotient.mk raySetoid (qmk dir) := by
            rw [hq_val]
            exact Quotient.sound ⟨ct⁻¹, by rw [inv_smul_smul]⟩
          rw [hsame_class] at hwRep
          have heq_smul : (ct : F) • qmk dir = (c₀ : F) • qmk dir := by
            rw [← Units.smul_def, ← hq_val, hwRep, ← hc₀, Units.smul_def]
          have hsub_smul : ((ct : F) - (c₀ : F)) • qmk dir = 0 := by
            rw [sub_smul, heq_smul, sub_self]
          rcases smul_eq_zero.mp hsub_smul with hdiff | h0
          · have htc : t = (c₀ : F) := sub_eq_zero.mp hdiff
            have hv_eq : vOf B.1 j = vOf B.1 j_star := by
              rw [← ht, htc, hj_star]
            have hj_eq : j = j_star := hvOf_inj B.1 hv_eq
            subst hj_eq; rfl
          · exact absurd h0 hqdir_ne
        · rintro rfl
          refine ⟨Finset.mem_image.mpr ⟨j_star, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
          · intro hmemT
            have hq0 : qmk (vOf B.1 j_star - b) = 0 := by
              change Submodule.Quotient.mk (vOf B.1 j_star - b) = (0 : Qspace)
              rw [Submodule.Quotient.mk_eq_zero]
              have : vOf B.1 j_star ∈ affineLine b u₀ := by rwa [hTeq]
              simp only [affineLine, Finset.mem_image, Finset.mem_univ, true_and] at this
              rcases this with ⟨t, ht⟩
              rw [← ht, add_sub_cancel_left]
              exact Submodule.smul_mem D t (Submodule.subset_span (Set.mem_singleton u₀))
            have hq1 : qmk (vOf B.1 j_star - b) = (c₀ : F) • qmk dir := by
              rw [hj_star]
              simp only [v_star]
              rw [add_sub_right_comm, map_add, hq_v0, zero_add, map_smul]
            rw [hq1] at hq0
            rcases smul_eq_zero.mp hq0 with hc0 | h0
            · exact c₀.ne_zero hc0
            · exact hqdir_ne h0
          · have hq1 : qmk (vOf B.1 j_star - b) = c₀ • qmk dir := by
              rw [hj_star]
              simp only [v_star]
              rw [add_sub_right_comm, map_add, hq_v0, zero_add, map_smul]; rfl
            have hsame : Quotient.mk raySetoid (qmk (vOf B.1 j_star - b)) =
                Quotient.mk raySetoid (qmk dir) := by
              rw [hq1]; exact Quotient.sound ⟨c₀⁻¹, by rw [inv_smul_smul]⟩
            rw [hsame, hq1, hc₀]
      -- Part 2: Vertices over `T.1.val` (`v ∈ T.1.val`).
      by_cases hm1 : m = 1
      · -- If `m = 1`, no distinct block projects to `T.1`.
        refine ⟨C_off, hC_off_disj, fun i' hi' hmeet => ?_⟩
        have hBne : (emb i').1 ≠ T.1 := by
          intro hL_eq
          haveI : Subsingleton (ZMod m) := by subst hm1; infer_instance
          have heqB : emb i' = T := by
            rcases h1 : emb i' with ⟨L₁, α₁, β₁⟩
            rcases h2 : T with ⟨L₂, α₂, β₂⟩
            rw [h1, h2] at hL_eq
            dsimp only at hL_eq
            subst hL_eq
            congr 1; ext <;> exact Subsingleton.elim _ _
          exact hi' (emb.injective heqB)
        rw [hC_off_hit (emb i') hBne hmeet]
        exact odd_one
      · have hm_gt : 1 < m := by omega
        rcases hω_prop hm_gt with ⟨hord, hunit⟩
        let μ : Subgroup (ZMod m)ˣ := Subgroup.zpowers ω
        -- `μ` acts freely on `(ZMod m) \ {0}`.
        have hμ_free : ∀ u₁ u₂ : μ, ∀ x : ZMod m, x ≠ 0 →
            (u₁.val : ZMod m) * x = (u₂.val : ZMod m) * x → u₁ = u₂ := by
          intro u₁ u₂ x hx heq
          have hmem : u₁.val * u₂.val⁻¹ ∈ μ := μ.mul_mem u₁.property (μ.inv_mem u₂.property)
          have hpow_ex : ∃ r < q - 1, ω ^ r = u₁.val * u₂.val⁻¹ := by
            rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
            have hpos : 0 < orderOf ω := by omega
            let r := (k % (orderOf ω : ℤ)).toNat
            have hr_lt : r < q - 1 := by
              have h1 := Int.emod_lt_of_pos k (by exact_mod_cast hpos : (0 : ℤ) < orderOf ω)
              have h2 := Int.emod_nonneg k (by exact_mod_cast (ne_of_gt hpos) : (orderOf ω : ℤ) ≠ 0)
              omega
            refine ⟨r, hr_lt, ?_⟩
            rw [← hk]
            have hr_int : (r : ℤ) = k % (orderOf ω : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast (ne_of_gt hpos)))
            rw [← zpow_natCast, hr_int]
            have hdiv := Int.emod_add_mul_ediv k (orderOf ω : ℤ)
            have hk_eq : k = k % (orderOf ω : ℤ) + (orderOf ω : ℤ) * (k / (orderOf ω : ℤ)) := by linarith
            conv_rhs => rw [hk_eq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
          rcases hpow_ex with ⟨r, hr_lt, hr_eq⟩
          by_cases hr0 : r = 0
          · subst hr0; simp only [pow_zero] at hr_eq
            exact Subtype.ext (mul_inv_eq_one.mp hr_eq.symm)
          · exfalso
            have hu := hunit r (by omega) (by omega)
            have hmul0 : ((ω : ZMod m) ^ r - 1) * ((u₂.val : ZMod m) * x) = 0 := by
              have h1 : (ω : ZMod m) ^ r = (u₁.val : ZMod m) * ((u₂.val⁻¹ : (ZMod m)ˣ) : ZMod m) := by
                rw [← Units.val_pow_eq_pow_val, hr_eq, Units.val_mul]
              rw [h1, sub_mul, one_mul, mul_assoc, ← mul_assoc ((u₂.val⁻¹ : (ZMod m)ˣ) : ZMod m)]
              have hinv : ((u₂.val⁻¹ : (ZMod m)ˣ) : ZMod m) * (u₂.val : ZMod m) = 1 := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
              rw [hinv, one_mul, heq, sub_self]
            rcases hu with ⟨v, hv⟩
            have h2 := congrArg (((v⁻¹ : (ZMod m)ˣ) : ZMod m) * ·) hmul0
            simp only [mul_zero, ← mul_assoc, ← hv] at h2
            have hinvv : ((v⁻¹ : (ZMod m)ˣ) : ZMod m) * (v : ZMod m) = 1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            rw [hinvv, one_mul] at h2
            have h3 := congrArg (((u₂.val⁻¹ : (ZMod m)ˣ) : ZMod m) * ·) h2
            simp only [mul_zero, ← mul_assoc] at h3
            have hinv2 : ((u₂.val⁻¹ : (ZMod m)ˣ) : ZMod m) * (u₂.val : ZMod m) = 1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            rw [hinv2, one_mul] at h3
            exact hx h3
        -- Orbit equivalence relation of `μ` on `ZMod m`.
        let orbSetoid : Setoid (ZMod m) :=
          { r := fun x y => ∃ u : μ, (u.val : ZMod m) * x = y
            iseqv := ⟨fun x => ⟨1, by simp⟩,
              fun ⟨u, h⟩ => ⟨u⁻¹, by
                rw [← h, ← mul_assoc]
                have : ((u⁻¹).val : ZMod m) * (u.val : ZMod m) = 1 := by
                  rw [← Units.val_mul]; change ((u⁻¹ * u : μ).val : ZMod m) = 1; simp
                rw [this, one_mul]⟩,
              fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ => ⟨u₂ * u₁, by
                rw [← h₂, ← h₁, ← mul_assoc]; rfl⟩⟩ }
        -- Transversal `Q ⊆ (ZMod m) \ {0}` containing one element per `μ`-orbit.
        let Q : Finset (ZMod m) := Finset.univ.filter fun x =>
          x ≠ 0 ∧ x = @Quotient.out _ orbSetoid (Quotient.mk orbSetoid x)
        have hQ_hit : ∀ x : ZMod m, x ≠ 0 →
            ∃! u : μ, (u.val : ZMod m) * x ∈ Q := by
          intro x hx
          have hrel : orbSetoid.r x (@Quotient.out _ orbSetoid (Quotient.mk orbSetoid x)) :=
            Quotient.exact (Quotient.out_eq (Quotient.mk orbSetoid x)).symm
          rcases hrel with ⟨u₀, hu₀⟩
          refine ⟨u₀, ?_, ?_⟩
          · simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro h0
              have := congrArg (((u₀.val⁻¹ : (ZMod m)ˣ) : ZMod m) * ·) h0
              simp only [mul_zero, ← mul_assoc] at this
              have hinv : ((u₀.val⁻¹ : (ZMod m)ˣ) : ZMod m) * (u₀.val : ZMod m) = 1 := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
              rw [hinv, one_mul] at this
              exact hx this
            · have hsame : Quotient.mk orbSetoid ((u₀.val : ZMod m) * x) = Quotient.mk orbSetoid x :=
                Quotient.sound ⟨u₀⁻¹, by
                  rw [← mul_assoc]
                  have : ((u₀⁻¹).val : ZMod m) * (u₀.val : ZMod m) = 1 := by
                    rw [← Units.val_mul]; change ((u₀⁻¹ * u₀ : μ).val : ZMod m) = 1; simp
                  rw [this, one_mul]⟩
              rw [hsame, hu₀]
          · intro u hu
            simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            have hsame : Quotient.mk orbSetoid ((u.val : ZMod m) * x) = Quotient.mk orbSetoid x :=
              Quotient.sound ⟨u⁻¹, by
                rw [← mul_assoc]
                have : ((u⁻¹).val : ZMod m) * (u.val : ZMod m) = 1 := by
                  rw [← Units.val_mul]; change ((u⁻¹ * u : μ).val : ZMod m) = 1; simp
                rw [this, one_mul]⟩
            rw [hsame] at hu
            exact hμ_free u u₀ x hx (hu.2.trans hu₀.symm)
        -- Parity-adjusting set `S₀ ⊆ (ZMod m) \ {0}`.
        let S₀ : Finset (ZMod m) := Finset.univ.filter fun x =>
          x ≠ 0 ∧ Even (Finset.univ.filter (fun u : μ => u ≠ 1 ∧ x * (1 - (u.val : ZMod m)) ∈ Q)).card
        -- `C_on ⊆ (T.1.val × ZMod m) \ blockSet T`.
        let C_on : Finset V := Finset.univ.filter fun w =>
          ∃ j : Fin q, vOf T.1 j = w.1 ∧
            let Δ := w.2 - (T.2.1 * ξ j + T.2.2)
            Δ ≠ 0 ∧ ((j.val = 0 ∧ Δ ∈ S₀) ∨ (j.val ≠ 0 ∧ Δ ∈ Q))
        have hC_on_disj : Disjoint C_on (blockSet T) := by
          rw [Finset.disjoint_left]
          intro w hwC hwT
          simp only [C_on, Finset.mem_filter, Finset.mem_univ, true_and] at hwC
          simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hwT
          rcases hwC with ⟨j₁, hv₁, hΔne, _⟩
          rcases hwT with ⟨j₂, rfl⟩
          have hj : j₁ = j₂ := hvOf_inj T.1 hv₁
          subst hj
          exact hΔne (sub_self _)
        have hC_disj_off_on : Disjoint C_off C_on := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have hnot : w.1 ∉ T.1.val := (Finset.mem_filter.mp hw1).2.1
          rcases (Finset.mem_filter.mp hw2).2 with ⟨j, hv, _⟩
          exact hnot (hv ▸ hvOf_mem T.1 j)
        -- Bijection between `Fin (q - 1)` and `μ` via `k ↦ ω ^ k`.
        have hμ_bij : Function.Bijective (fun k : Fin (q - 1) =>
            (⟨ω ^ k.val, Subgroup.npow_mem_zpowers ω k.val⟩ : μ)) := by
          refine ⟨?_, ?_⟩
          · intro k₁ k₂ h
            have heq : ω ^ k₁.val = ω ^ k₂.val := congrArg Subtype.val h
            have hmod : k₁.val % orderOf ω = k₂.val % orderOf ω := pow_inj_mod.mp heq
            rw [hord, Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hmod
            exact Fin.ext hmod
          · intro ⟨u, hu⟩
            rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, hk⟩
            have hpos : 0 < orderOf ω := by omega
            let r := (k % (orderOf ω : ℤ)).toNat
            have hr_lt : r < q - 1 := by
              have h1 := Int.emod_lt_of_pos k (by exact_mod_cast hpos : (0 : ℤ) < orderOf ω)
              have h2 := Int.emod_nonneg k (by exact_mod_cast (ne_of_gt hpos) : (orderOf ω : ℤ) ≠ 0)
              omega
            refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
            dsimp only
            rw [← hk]
            have hr_int : (r : ℤ) = k % (orderOf ω : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast (ne_of_gt hpos)))
            rw [← zpow_natCast, hr_int]
            have hdiv := Int.emod_add_mul_ediv k (orderOf ω : ℤ)
            have hk_eq : k = k % (orderOf ω : ℤ) + (orderOf ω : ℤ) * (k / (orderOf ω : ℤ)) := by linarith
            conv_rhs => rw [hk_eq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
        let μEquiv : Fin (q - 1) ≃ μ := Equiv.ofBijective _ hμ_bij
        -- Show `Odd (blockSet B ∩ C_on).card` when `B.1 = T.1`, `B ≠ T`, and `B` meets `T`.
        have hC_on_hit : ∀ B : BlockIdx, B.1 = T.1 → B ≠ T → (blockSet B ∩ blockSet T).Nonempty →
            Odd (blockSet B ∩ C_on).card := by
          intro B hBL hBne hmeet
          rcases hmeet with ⟨w₀, hw₀⟩
          rcases Finset.mem_inter.mp hw₀ with ⟨hw₀B, hw₀T⟩
          simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hw₀B hw₀T
          rcases hw₀B with ⟨j₀B, rfl⟩
          rcases hw₀T with ⟨j₀, hj₀⟩
          rcases B with ⟨L_B, α', β'⟩
          rcases T with ⟨L_T, α_T, β_T⟩
          dsimp only at hBL hBne hj₀ C_on ⊢
          subst hBL
          have hj_eq : j₀ = j₀B := hvOf_inj L_B (Prod.mk.inj hj₀).1
          subst hj_eq
          have ha₀ : α_T * ξ j₀ + β_T = α' * ξ j₀ + β' := (Prod.mk.inj hj₀).2
          let α : ZMod m := α' - α_T
          have hα_ne : α ≠ 0 := by
            intro h0
            have hα_eq : α' = α_T := sub_eq_zero.mp h0
            subst hα_eq
            have hβ_eq : β' = β_T := (add_left_cancel ha₀).symm
            subst hβ_eq
            exact hBne rfl
          -- For every `j : Fin q`, the fiber difference is `Δ_j = α * (ξ j - ξ j₀)`.
          have hΔ_eq : ∀ j : Fin q,
              (α' * ξ j + β') - (α_T * ξ j + β_T) = α * (ξ j - ξ j₀) := by
            intro j
            have hβ_sub : β' - β_T = -(α * ξ j₀) := by
              have : (α' - α_T) * ξ j₀ + (β' - β_T) = 0 := by
                calc (α' - α_T) * ξ j₀ + (β' - β_T)
                    = (α' * ξ j₀ + β') - (α_T * ξ j₀ + β_T) := by ring
                  _ = 0 := sub_eq_zero.mpr ha₀.symm
              simpa [α] using eq_neg_of_add_eq_zero_right this
            calc (α' * ξ j + β') - (α_T * ξ j + β_T)
                = α * ξ j + (β' - β_T) := by simp [α]; ring
              _ = α * ξ j + (-(α * ξ j₀)) := by rw [hβ_sub]
              _ = α * (ξ j - ξ j₀) := by ring
          -- Express `(blockSet B ∩ C_on).card` as the count of `j : Fin q` meeting `C_on`.
          have hcard_eq : (blockSet (L_B, α', β') ∩ C_on).card =
              (Finset.univ.filter fun j : Fin q =>
                α * (ξ j - ξ j₀) ≠ 0 ∧
                ((j.val = 0 ∧ α * (ξ j - ξ j₀) ∈ S₀) ∨
                 (j.val ≠ 0 ∧ α * (ξ j - ξ j₀) ∈ Q))).card := by
            refine Finset.card_bij (fun w hw => (lineEnum L_B).symm ⟨w.1, by
                have h1 := (Finset.mem_inter.mp hw).1
                simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at h1
                rcases h1 with ⟨j, rfl⟩; exact hvOf_mem L_B j⟩) ?_ ?_ ?_
            · intro w hw
              rcases Finset.mem_inter.mp hw with ⟨hwB, hwC⟩
              simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hwB
              rcases hwB with ⟨j, rfl⟩
              have hj_simp : (lineEnum L_B).symm ⟨vOf L_B j, hvOf_mem L_B j⟩ = j := by
                simp [vOf]
              simp only [hj_simp, Finset.mem_filter, Finset.mem_univ, true_and]
              simp only [C_on, Finset.mem_filter, Finset.mem_univ, true_and] at hwC
              rcases hwC with ⟨j', hj'v, hrest⟩
              have hjj' : j' = j := hvOf_inj L_B hj'v
              rw [hjj'] at hrest
              simpa [hΔ_eq j] using hrest
            · intro w₁ hw₁ w₂ hw₂ heq
              have h1 := (Finset.mem_inter.mp hw₁).1
              have h2 := (Finset.mem_inter.mp hw₂).1
              simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
              rcases h1 with ⟨j₁, rfl⟩
              rcases h2 with ⟨j₂, rfl⟩
              have heq' : j₁ = j₂ := by simpa [vOf] using heq
              subst heq'; rfl
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨(vOf L_B j, α' * ξ j + β'), ?_, by simp [vOf]⟩
              refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
              simp only [C_on, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨j, rfl, by simpa [hΔ_eq j] using hj⟩
          rw [hcard_eq]
          by_cases hj0 : j₀.val = 0
          · -- Subcase `j₀ = 0`: `Δ_j = α * ξ j` traverses `α * μ` bijectively for `j ≠ 0`, hitting `Q` once.
            have hj₀_eq : j₀ = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hj₀_eq]
            have hcard1 : (Finset.univ.filter fun j : Fin q =>
                α * (ξ j - ξ ⟨0, by omega⟩) ≠ 0 ∧
                ((j.val = 0 ∧ α * (ξ j - ξ ⟨0, by omega⟩) ∈ S₀) ∨
                 (j.val ≠ 0 ∧ α * (ξ j - ξ ⟨0, by omega⟩) ∈ Q))).card = 1 := by
              rcases hQ_hit α hα_ne with ⟨u₀, hu₀Q, hu₀_uniq⟩
              let k₀ := μEquiv.symm u₀
              have hk₀_lt := k₀.isLt
              let j_hit : Fin q := ⟨k₀.val + 1, by omega⟩
              suffices hsing : (Finset.univ.filter fun j : Fin q =>
                  α * (ξ j - ξ ⟨0, by omega⟩) ≠ 0 ∧
                  ((j.val = 0 ∧ α * (ξ j - ξ ⟨0, by omega⟩) ∈ S₀) ∨
                   (j.val ≠ 0 ∧ α * (ξ j - ξ ⟨0, by omega⟩) ∈ Q))) = {j_hit} by
                rw [hsing, Finset.card_singleton]
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hξ0, sub_zero]
              constructor
              · rintro ⟨hΔne, hdisj⟩
                have hjlt := j.isLt
                have hjne0 : j.val ≠ 0 := by
                  intro h0
                  have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
                  rw [hjeq, hξ0, mul_zero] at hΔne; exact hΔne rfl
                rcases hdisj with ⟨h0, _⟩ | ⟨_, hQmem⟩
                · exact absurd h0 hjne0
                · let k : Fin (q - 1) := ⟨j.val - 1, by omega⟩
                  have hj_eq : j = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                  have hξk : ξ j = ((μEquiv k).val : ZMod m) := by
                    rw [hj_eq, hξ_succ k]; rfl
                  rw [hξk, mul_comm] at hQmem
                  have hu_eq : μEquiv k = u₀ := hu₀_uniq (μEquiv k) hQmem
                  have hk_eq : k = k₀ := μEquiv.injective (by simp [k₀, hu_eq])
                  have hk_val : k.val = k₀.val := congrArg Fin.val hk_eq
                  exact Fin.ext (by dsimp [j_hit, k] at hk_val ⊢; omega)
              · rintro rfl
                have hξk0 : ξ j_hit = (u₀.val : ZMod m) := by
                  have := hξ_succ k₀
                  change ξ j_hit = ((μEquiv k₀).val : ZMod m) at this
                  simpa [k₀] using this
                rw [hξk0, mul_comm]
                refine ⟨?_, Or.inr ⟨by simp [j_hit], hu₀Q⟩⟩
                exact (Finset.mem_filter.mp hu₀Q).2.1
            rw [hcard1]; exact odd_one
          · -- Subcase `j₀ ≠ 0`: `x = -α * ξ j₀ ≠ 0`, `Δ_0 = x`, and for `j ∉ {0, j₀}`, `Δ_j = x * (1 - u)`.
            have hj₀_lt := j₀.isLt
            let k₀ : Fin (q - 1) := ⟨j₀.val - 1, by omega⟩
            have hj₀_eq : j₀ = ⟨k₀.val + 1, by omega⟩ := Fin.ext (by dsimp [k₀]; omega)
            let u₀ : μ := μEquiv k₀
            have hξj0 : ξ j₀ = (u₀.val : ZMod m) := by
              rw [hj₀_eq, hξ_succ k₀]; rfl
            let x : ZMod m := -(α * (u₀.val : ZMod m))
            have hx_ne : x ≠ 0 := by
              intro h0
              have h1 : α * (u₀.val : ZMod m) = 0 := neg_eq_zero.mp h0
              have h2 := congrArg (· * ((u₀.val⁻¹ : (ZMod m)ˣ) : ZMod m)) h1
              simp only [zero_mul, mul_assoc] at h2
              have hinv : (u₀.val : ZMod m) * ((u₀.val⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
              rw [hinv, mul_one] at h2
              exact hα_ne h2
            -- Split the filtered set into `j = 0` and `j ≠ 0`.
            let F_all := Finset.univ.filter fun j : Fin q =>
              α * (ξ j - ξ j₀) ≠ 0 ∧
              ((j.val = 0 ∧ α * (ξ j - ξ j₀) ∈ S₀) ∨
               (j.val ≠ 0 ∧ α * (ξ j - ξ j₀) ∈ Q))
            let F_zero := F_all.filter (fun j => j.val = 0)
            let F_pos := F_all.filter (fun j => j.val ≠ 0)
            have hsplit : F_all.card = F_zero.card + F_pos.card := by
              have h := Finset.card_filter_add_card_filter_not (s := F_all) (p := fun j => j.val = 0)
              exact h.symm
            have hF_zero : F_zero.card = if x ∈ S₀ then 1 else 0 := by
              by_cases hxS : x ∈ S₀
              · rw [if_pos hxS]
                suffices hsing : F_zero = {⟨0, by omega⟩} by rw [hsing, Finset.card_singleton]
                ext j
                simp only [F_zero, F_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · rintro ⟨_, hj0'⟩; exact Fin.ext hj0'
                · rintro rfl
                  have hΔ0 : α * (ξ ⟨0, by omega⟩ - ξ j₀) = x := by
                    rw [hξ0, hξj0]; simp [x]
                  rw [hΔ0]
                  exact ⟨⟨hx_ne, Or.inl ⟨rfl, hxS⟩⟩, rfl⟩
              · rw [if_neg hxS]
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro j hj
                simp only [F_zero, F_all, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                have hj0' : j = ⟨0, by omega⟩ := Fin.ext hj.2
                rw [hj0'] at hj
                have hΔ0 : α * (ξ ⟨0, by omega⟩ - ξ j₀) = x := by
                  rw [hξ0, hξj0]; simp [x]
                rw [hΔ0] at hj
                rcases hj.1.2 with ⟨_, hmem⟩ | ⟨hne0, _⟩
                · exact hxS hmem
                · exact hne0 rfl
            have hF_pos : F_pos.card =
                (Finset.univ.filter (fun u : μ => u ≠ 1 ∧ x * (1 - (u.val : ZMod m)) ∈ Q)).card := by
              refine Finset.card_bij
                (fun j hj =>
                  have hjne : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
                  have hjlt := j.isLt
                  μEquiv ⟨j.val - 1, by omega⟩ * u₀⁻¹) ?_ ?_ ?_
              · intro j hj
                have hjlt := j.isLt
                simp only [F_pos, F_all, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rcases hj with ⟨⟨hΔne, hdisj⟩, hjne⟩
                rcases hdisj with ⟨h0, _⟩ | ⟨_, hQmem⟩
                · exact absurd h0 hjne
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  let k : Fin (q - 1) := ⟨j.val - 1, by omega⟩
                  have hj_eq : j = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                  have hξk : ξ j = ((μEquiv k).val : ZMod m) := by
                    rw [hj_eq, hξ_succ k]; rfl
                  have hΔ_rew : α * (ξ j - ξ j₀) = x * (1 - ((μEquiv k * u₀⁻¹ : μ).val : ZMod m)) := by
                    rw [hξk, hξj0]
                    have hmul_val : ((μEquiv k * u₀⁻¹ : μ).val : ZMod m) =
                        ((μEquiv k).val : ZMod m) * ((u₀.val⁻¹ : (ZMod m)ˣ) : ZMod m) := rfl
                    rw [hmul_val]
                    simp only [x]
                    have hinv : (u₀.val : ZMod m) * ((u₀.val⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
                      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
                    calc α * (((μEquiv k).val : ZMod m) - (u₀.val : ZMod m))
                        = -(α * (u₀.val : ZMod m)) + α * ((μEquiv k).val : ZMod m) * 1 := by ring
                      _ = -(α * (u₀.val : ZMod m)) + α * ((μEquiv k).val : ZMod m) *
                            ((u₀.val : ZMod m) * ((u₀.val⁻¹ : (ZMod m)ˣ) : ZMod m)) := by rw [hinv]
                      _ = -(α * (u₀.val : ZMod m)) *
                            (1 - ((μEquiv k).val : ZMod m) * ((u₀.val⁻¹ : (ZMod m)ˣ) : ZMod m)) := by ring
                  refine ⟨?_, ?_⟩
                  · intro h1
                    have heq_u : μEquiv k = u₀ := mul_inv_eq_one.mp h1
                    have hk_eq : k = k₀ := μEquiv.injective heq_u
                    have hk_val : k.val = k₀.val := congrArg Fin.val hk_eq
                    have hj_eq0 : j = j₀ := Fin.ext (by
                      have h1' : k.val = j.val - 1 := rfl
                      have h2' : k₀.val = j₀.val - 1 := rfl
                      omega)
                    rw [hj_eq0] at hΔne
                    exact hΔne (by simp)
                  · rwa [← hΔ_rew]
              · intro j₁ hj₁ j₂ hj₂ heq
                have hj₁ne : j₁.val ≠ 0 := (Finset.mem_filter.mp hj₁).2
                have hj₂ne : j₂.val ≠ 0 := (Finset.mem_filter.mp hj₂).2
                have hmul := mul_right_cancel heq
                have hk_eq := μEquiv.injective hmul
                have hval : j₁.val - 1 = j₂.val - 1 := congrArg Fin.val hk_eq
                exact Fin.ext (by omega)
              · intro u hu
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                let k : Fin (q - 1) := μEquiv.symm (u * u₀)
                have hk_lt := k.isLt
                let j : Fin q := ⟨k.val + 1, by omega⟩
                have hξj : ξ j = ((u * u₀ : μ).val : ZMod m) := by
                  have := hξ_succ k
                  change ξ j = ((μEquiv k).val : ZMod m) at this
                  simpa [k] using this
                have hΔ_rew : α * (ξ j - ξ j₀) = x * (1 - (u.val : ZMod m)) := by
                  rw [hξj, hξj0]
                  have hmul_val : ((u * u₀ : μ).val : ZMod m) = (u.val : ZMod m) * (u₀.val : ZMod m) := rfl
                  rw [hmul_val]; simp only [x]; ring
                refine ⟨j, ?_, ?_⟩
                · simp only [F_pos, F_all, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨⟨?_, Or.inr ⟨by simp [j], by rw [hΔ_rew]; exact hu.2⟩⟩, by simp [j]⟩
                  rw [hΔ_rew]
                  exact (Finset.mem_filter.mp hu.2).2.1
                · have hjval : j.val - 1 = k.val := by dsimp [j]
                  have hlt : j.val - 1 < q - 1 := by omega
                  have hkj : (⟨j.val - 1, hlt⟩ : Fin (q - 1)) = k := Fin.ext hjval
                  show μEquiv ⟨j.val - 1, _⟩ * u₀⁻¹ = u
                  rw [show (⟨j.val - 1, _⟩ : Fin (q - 1)) = k from hkj]
                  simp [k]
            -- Combine `F_zero.card + F_pos.card` to show `Odd F_all.card`.
            rw [hsplit, hF_zero, hF_pos]
            by_cases hxS : x ∈ S₀
            · rw [if_pos hxS]
              have hev : Even (Finset.univ.filter (fun u : μ => u ≠ 1 ∧ x * (1 - (u.val : ZMod m)) ∈ Q)).card :=
                (Finset.mem_filter.mp hxS).2.2
              rcases hev with ⟨t, ht⟩
              exact ⟨t, by omega⟩
            · rw [if_neg hxS, zero_add]
              have hnot_ev : ¬ Even (Finset.univ.filter (fun u : μ => u ≠ 1 ∧ x * (1 - (u.val : ZMod m)) ∈ Q)).card := by
                intro hev
                exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ne, hev⟩)
              exact Nat.not_even_iff_odd.mp hnot_ev
        -- Combine `C = C_off ∪ C_on`.
        refine ⟨C_off ∪ C_on, Finset.disjoint_union_left.mpr ⟨hC_off_disj, hC_on_disj⟩, fun i' hi' hmeet => ?_⟩
        rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
          (hC_disj_off_on.mono Finset.inter_subset_right Finset.inter_subset_right)]
        by_cases hL : (emb i').1 = T.1
        · have hdisj_off : blockSet (emb i') ∩ C_off = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hwB, hwOff⟩
            simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hwB
            rcases hwB with ⟨j, rfl⟩
            exact (Finset.mem_filter.mp hwOff).2.1 (hL ▸ hvOf_mem (emb i').1 j)
          rw [hdisj_off, Finset.card_empty, zero_add]
          exact hC_on_hit (emb i') hL (fun heq => hi' (emb.injective heq)) hmeet
        · have hdisj_on : blockSet (emb i') ∩ C_on = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hwB, hwOn⟩
            simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hwB
            rcases hwB with ⟨jB, rfl⟩
            rcases (Finset.mem_filter.mp hwOn).2 with ⟨jT, hjTv, hΔne, _⟩
            -- `vOf (emb i').1 jB = vOf T.1 jT ∈ (emb i').1.val ∩ T.1.val`.
            -- Since `emb i'` meets `T` at some vertex `w₀`, `w₀.1 ∈ (emb i').1.val ∩ T.1.val`.
            -- Two distinct lines meet in at most one point, so `vOf T.1 jT = w₀.1`,
            -- forcing `w = w₀ ∈ blockSet T`, contradicting `hC_on_disj`!
            rcases hmeet with ⟨w₀, hw₀⟩
            rcases Finset.mem_inter.mp hw₀ with ⟨hw₀B, hw₀T⟩
            have hv₀B : w₀.1 ∈ (emb i').1.val := by
              simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hw₀B
              rcases hw₀B with ⟨j, rfl⟩; exact hvOf_mem (emb i').1 j
            have hv₀T : w₀.1 ∈ T.1.val := by
              simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hw₀T
              rcases hw₀T with ⟨j, rfl⟩; exact hvOf_mem T.1 j
            have hv_eq : vOf T.1 jT = w₀.1 := by
              by_contra hne_v
              rcases exists_unique_affineLine hne_v with ⟨L, _, huniq⟩
              have e1 := huniq (emb i').1.val ⟨(emb i').1.property, hjTv ▸ hvOf_mem (emb i').1 jB, hv₀B⟩
              have e2 := huniq T.1.val ⟨T.1.property, hvOf_mem T.1 jT, hv₀T⟩
              exact hL (Subtype.ext (e1.trans e2.symm))
            -- Now `w` and `w₀` both lie in `blockSet (emb i')` with the same first coordinate, so `w = w₀`.
            simp only [blockSet, Finset.mem_image, Finset.mem_univ, true_and] at hw₀B
            rcases hw₀B with ⟨j₀B, hw₀_eq⟩
            have hj_eq : jB = j₀B := hvOf_inj (emb i').1 (by
              have : w₀.1 = vOf (emb i').1 j₀B := by rw [← hw₀_eq]
              exact hjTv.symm.trans (hv_eq.trans this))
            subst hj_eq
            have hw_eq : (vOf (emb i').1 jB, (emb i').2.1 * ξ jB + (emb i').2.2) = w₀ := hw₀_eq
            exact Finset.disjoint_left.mp hC_on_disj hwOn (hw_eq.symm ▸ hw₀T)
          rw [hdisj_on, Finset.card_empty, add_zero, hC_off_hit (emb i') hL hmeet]
          exact odd_one
    rcases hex_C with ⟨C, hC_disj, hC_odd⟩
    -- Build the `q + 2` pairwise disjoint recovery sets in `Fin (s + (q^d * m + 1))`.
    let sysCol : Fin s → Fin (s + (q ^ d * m + 1)) := fun i' => ⟨i'.val, by omega⟩
    let parCol : Option V → Fin (s + (q ^ d * m + 1)) := fun o =>
      ⟨s + (parEquiv o).val, by omega⟩
    have hsys_inj : Function.Injective sysCol := fun a b h => Fin.ext (by simpa [sysCol] using congrArg Fin.val h)
    have hpar_inj : Function.Injective parCol := fun a b h =>
      parEquiv.injective (Fin.ext (by have := congrArg Fin.val h; dsimp [parCol] at this; omega))
    have hsys_ne_par : ∀ i' o, sysCol i' ≠ parCol o := fun i' o h => by
      have := congrArg Fin.val h; dsimp [sysCol, parCol] at this; omega
    let R0 : Finset (Fin (s + (q ^ d * m + 1))) := {sysCol i}
    let Rw : Fin q → Finset (Fin (s + (q ^ d * m + 1))) := fun j =>
      let w := (vOf T.1 j, T.2.1 * ξ j + T.2.2)
      insert (parCol (some w))
        ((Finset.univ.filter (fun i' : Fin s => i' ≠ i ∧ w ∈ blockSet (emb i'))).image sysCol)
    let Rlast : Finset (Fin (s + (q ^ d * m + 1))) :=
      insert (parCol none)
        ((C.image (fun w => parCol (some w))) ∪
         ((Finset.univ.filter (fun i' : Fin s =>
           Disjoint (blockSet (emb i')) (blockSet T) ∧ Even (blockSet (emb i') ∩ C).card)).image sysCol))
    let R : Fin (q + 2) → Finset (Fin (s + (q ^ d * m + 1))) := fun a =>
      if h0 : a.val = 0 then R0
      else if h1 : a.val ≤ q then Rw ⟨a.val - 1, by omega⟩
      else Rlast
    refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
    · -- Pairwise disjointness of the `q + 2` recovery sets.
      have hdisj_0_w : ∀ j, Disjoint R0 (Rw j) := by
        intro j
        rw [Finset.disjoint_singleton_left]
        simp only [Rw, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro (h | ⟨i', ⟨hne, _⟩, hcol⟩)
        · exact hsys_ne_par i _ h
        · exact hne (hsys_inj hcol)
      have hdisj_0_last : Disjoint R0 Rlast := by
        rw [Finset.disjoint_singleton_left]
        simp only [Rlast, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rintro (h | ⟨w, _, h⟩ | ⟨i', ⟨hdisj, _⟩, hcol⟩)
        · exact hsys_ne_par i _ h
        · exact hsys_ne_par i _ h.symm
        · have hi' : i' = i := hsys_inj hcol
          subst hi'
          have hne_T : (blockSet T).Nonempty :=
            ⟨(vOf T.1 ⟨0, by omega⟩, T.2.1 * ξ ⟨0, by omega⟩ + T.2.2),
              Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
          rcases hne_T with ⟨w, hw⟩
          exact Finset.disjoint_left.mp hdisj hw hw
      have hdisj_w_w : ∀ j₁ j₂ : Fin q, j₁ ≠ j₂ → Disjoint (Rw j₁) (Rw j₂) := by
        intro j₁ j₂ hne
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        simp only [Rw, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        let w₁ := (vOf T.1 j₁, T.2.1 * ξ j₁ + T.2.2)
        let w₂ := (vOf T.1 j₂, T.2.1 * ξ j₂ + T.2.2)
        have hwne : w₁ ≠ w₂ := fun h => hne (hvOf_inj T.1 (Prod.mk.inj h).1)
        rcases hc1 with rfl | ⟨i₁, ⟨hi₁ne, hw₁i₁⟩, rfl⟩
        · rcases hc2 with h | ⟨i₂, _, h⟩
          · exact hwne (Option.some.inj (hpar_inj h))
          · exact hsys_ne_par i₂ _ h
        · rcases hc2 with h | ⟨i₂, ⟨hi₂ne, hw₂i₂⟩, hcol⟩
          · exact hsys_ne_par i₁ _ h
          · have hi_eq : i₂ = i₁ := hsys_inj hcol
            subst hi_eq
            have hw₁T : w₁ ∈ blockSet T := Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩
            have hw₂T : w₂ ∈ blockSet T := Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, rfl⟩
            exact hwne (hblock_inter (emb i₂) T (fun h => hi₁ne (emb.injective h)) w₁ w₂ hw₁i₁ hw₁T hw₂i₂ hw₂T)
      have hdisj_w_last : ∀ j : Fin q, Disjoint (Rw j) Rlast := by
        intro j
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        let w := (vOf T.1 j, T.2.1 * ξ j + T.2.2)
        have hwT : w ∈ blockSet T := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        simp only [Rw, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc1
        simp only [Rlast, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hc2
        rcases hc1 with rfl | ⟨i₁, ⟨_, hwi₁⟩, rfl⟩
        · rcases hc2 with h | ⟨w', hw'C, h⟩ | ⟨i₂, _, h⟩
          · exact Option.some_ne_none w (hpar_inj h)
          · have hw_eq : w' = w := Option.some.inj (hpar_inj h)
            subst hw_eq
            exact Finset.disjoint_left.mp hC_disj hw'C hwT
          · exact hsys_ne_par i₂ _ h
        · rcases hc2 with h | ⟨w', _, h⟩ | ⟨i₂, ⟨hdisj, _⟩, hcol⟩
          · exact hsys_ne_par i₁ _ h
          · exact hsys_ne_par i₁ _ h.symm
          · have hi_eq : i₂ = i₁ := hsys_inj hcol
            subst hi_eq
            exact Finset.disjoint_left.mp hdisj hwi₁ hwT
      intro a b hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact absurd (Fin.ext (by omega)) hab
      · simp only [R, ha0, hb0, ↓reduceDIte]
        by_cases hb1 : b.val ≤ q
        · simp only [hb1, ↓reduceDIte]; exact hdisj_0_w _
        · simp only [hb1, ↓reduceDIte]; exact hdisj_0_last
      · simp only [R, ha0, hb0, ↓reduceDIte]
        by_cases ha1 : a.val ≤ q
        · simp only [ha1, ↓reduceDIte]; exact (hdisj_0_w _).symm
        · simp only [ha1, ↓reduceDIte]; exact hdisj_0_last.symm
      · simp only [R, ha0, hb0, ↓reduceDIte]
        by_cases ha1 : a.val ≤ q <;> by_cases hb1 : b.val ≤ q
        · simp only [ha1, hb1, ↓reduceDIte]
          exact hdisj_w_w _ _ (by intro h; apply hab; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        · simp only [ha1, hb1, ↓reduceDIte]; exact hdisj_w_last _
        · simp only [ha1, hb1, ↓reduceDIte]; exact (hdisj_w_last _).symm
        · exact absurd (Fin.ext (by omega)) hab
    · -- Sum of columns in each recovery set equals `e_i`.
      have hcol_sys : ∀ i' : Fin s, colVec (sysMatrix P) (sysCol i') = Pi.single i' 1 := by
        intro i'; ext ℓ
        simp only [colVec, sysMatrix, sysCol, Matrix.of_apply, i'.isLt, ↓reduceDIte, Pi.single_apply]
        by_cases h : ℓ = i'
        · subst h; simp
        · have hne : ℓ.val ≠ i'.val := fun hv => h (Fin.ext hv)
          simp [h, hne]
      have hcol_par_none : colVec (sysMatrix P) (parCol none) = fun _ => 1 := by
        ext ℓ
        have hnotlt : ¬ s + (parEquiv none).val < s := by omega
        have hsub : (⟨s + (parEquiv none).val - s, by omega⟩ : Fin (q ^ d * m + 1)) = parEquiv none :=
          Fin.ext (Nat.add_sub_cancel_left s _)
        simp [colVec, sysMatrix, parCol, hnotlt, hsub, P]
      have hcol_par_some : ∀ w : V,
          colVec (sysMatrix P) (parCol (some w)) = fun ℓ => if w ∈ blockSet (emb ℓ) then 1 else 0 := by
        intro w; ext ℓ
        have hnotlt : ¬ s + (parEquiv (some w)).val < s := by omega
        have hsub : (⟨s + (parEquiv (some w)).val - s, by omega⟩ : Fin (q ^ d * m + 1)) = parEquiv (some w) :=
          Fin.ext (Nat.add_sub_cancel_left s _)
        simp [colVec, sysMatrix, parCol, hnotlt, hsub, P]
      intro a
      by_cases ha0 : a.val = 0
      · simp only [R, ha0, ↓reduceDIte, R0, Finset.sum_singleton, hcol_sys]
      · by_cases ha1 : a.val ≤ q
        · simp only [R, ha0, ha1, ↓reduceDIte, Rw]
          let j : Fin q := ⟨a.val - 1, by omega⟩
          let w := (vOf T.1 j, T.2.1 * ξ j + T.2.2)
          have hwT : w ∈ blockSet T := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          have hnotmem : parCol (some w) ∉
              (Finset.univ.filter (fun i' : Fin s => i' ≠ i ∧ w ∈ blockSet (emb i'))).image sysCol := by
            simp only [Finset.mem_image, not_exists, not_and]
            intro i' _ h; exact hsys_ne_par i' _ h
          rw [Finset.sum_insert hnotmem, Finset.sum_image (fun x _ y _ h => hsys_inj h)]
          simp_rw [hcol_par_some, hcol_sys]
          ext ℓ
          simp only [Pi.add_apply, Finset.sum_apply, Pi.single_apply]
          by_cases hℓ : ℓ = i
          · subst hℓ
            simp [hwT, T]
          · by_cases hwℓ : w ∈ blockSet (emb ℓ)
            · have hmem : ℓ ∈ Finset.univ.filter (fun i' : Fin s => i' ≠ i ∧ w ∈ blockSet (emb i')) := by
                simp [hℓ, hwℓ]
              rw [if_pos hwℓ, Finset.sum_ite_eq, if_pos hmem, if_neg hℓ]
              exact CharTwo.add_self_eq_zero 1
            · have hnot : ℓ ∉ Finset.univ.filter (fun i' : Fin s => i' ≠ i ∧ w ∈ blockSet (emb i')) := by
                simp [hwℓ]
              rw [if_neg hwℓ, Finset.sum_ite_eq, if_neg hnot, if_neg hℓ, add_zero]
        · simp only [R, ha0, ha1, ↓reduceDIte, Rlast]
          let S_par := C.image (fun w => parCol (some w))
          let S_sys := (Finset.univ.filter (fun i' : Fin s =>
            Disjoint (blockSet (emb i')) (blockSet T) ∧ Even (blockSet (emb i') ∩ C).card)).image sysCol
          have hnot_none : parCol none ∉ S_par ∪ S_sys := by
            simp only [S_par, S_sys, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
            refine ⟨fun w _ h => Option.some_ne_none w (hpar_inj h),
              fun i' _ h => hsys_ne_par i' _ h⟩
          have hdisj_ps : Disjoint S_par S_sys := by
            rw [Finset.disjoint_left]
            intro c hc1 hc2
            simp only [S_par, S_sys, Finset.mem_image] at hc1 hc2
            rcases hc1 with ⟨w, _, rfl⟩
            rcases hc2 with ⟨i', _, h⟩
            exact hsys_ne_par i' _ h
          rw [Finset.sum_insert hnot_none, Finset.sum_union hdisj_ps]
          rw [Finset.sum_image (fun w₁ _ w₂ _ h => Option.some.inj (hpar_inj h))]
          rw [Finset.sum_image (fun x _ y _ h => hsys_inj h)]
          simp_rw [hcol_par_none, hcol_par_some, hcol_sys]
          ext ℓ
          simp only [Pi.add_apply, Finset.sum_apply, Pi.single_apply]
          have hsum_C : (∑ w ∈ C, if w ∈ blockSet (emb ℓ) then (1 : ZMod 2) else 0) =
              ((blockSet (emb ℓ) ∩ C).card : ZMod 2) := by
            rw [Finset.sum_boole, Finset.inter_comm]
            rfl
          rw [hsum_C]
          by_cases hℓ : ℓ = i
          · subst hℓ
            have hinter0 : (blockSet T ∩ C).card = 0 := by
              rw [Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty.mp hC_disj.symm]
            have hnot_in : ℓ ∉ Finset.univ.filter (fun i' : Fin s =>
                Disjoint (blockSet (emb i')) (blockSet T) ∧ Even (blockSet (emb i') ∩ C).card) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
              intro hdisj _
              have hw0 : (vOf T.1 ⟨0, by omega⟩, T.2.1 * ξ ⟨0, by omega⟩ + T.2.2) ∈ blockSet T :=
                Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
              exact Finset.disjoint_left.mp hdisj hw0 hw0
            rw [Finset.sum_ite_eq, if_neg hnot_in, if_pos rfl]
            simp [T, hinter0]
          · rw [if_neg hℓ]
            by_cases hdisj_ℓ : Disjoint (blockSet (emb ℓ)) (blockSet T)
            · by_cases hev : Even (blockSet (emb ℓ) ∩ C).card
              · have hmem : ℓ ∈ Finset.univ.filter (fun i' : Fin s =>
                    Disjoint (blockSet (emb i')) (blockSet T) ∧ Even (blockSet (emb i') ∩ C).card) := by
                  simp [hdisj_ℓ, hev]
                rw [Finset.sum_ite_eq, if_pos hmem]
                rcases hev with ⟨t, ht⟩
                have h2 : (2 : ZMod 2) = 0 := by decide
                rw [ht, Nat.cast_add, CharTwo.add_self_eq_zero, zero_add]
                exact CharTwo.add_self_eq_zero 1
              · have hnot : ℓ ∉ Finset.univ.filter (fun i' : Fin s =>
                    Disjoint (blockSet (emb i')) (blockSet T) ∧ Even (blockSet (emb i') ∩ C).card) := by
                  simp [hev]
                rw [Finset.sum_ite_eq, if_neg hnot, add_zero]
                rcases Nat.not_even_iff_odd.mp hev with ⟨t, ht⟩
                have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
                rw [ht, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]
                exact CharTwo.add_self_eq_zero 1
            · have hmeet : (blockSet (emb ℓ) ∩ blockSet T).Nonempty := by
                rw [Finset.not_disjoint_iff] at hdisj_ℓ
                rcases hdisj_ℓ with ⟨w, hw1, hw2⟩
                exact ⟨w, Finset.mem_inter.mpr ⟨hw1, hw2⟩⟩
              have hodd := hC_odd ℓ hℓ hmeet
              have hnot : ℓ ∉ Finset.univ.filter (fun i' : Fin s =>
                  Disjoint (blockSet (emb i')) (blockSet T) ∧ Even (blockSet (emb i') ∩ C).card) := by
                simp [hdisj_ℓ]
              rw [Finset.sum_ite_eq, if_neg hnot, add_zero]
              rcases hodd with ⟨t, ht⟩
              have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
              rw [ht, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]
              exact CharTwo.add_self_eq_zero 1
    · -- `R 0 = {sysCol i}`.
      simp [R, R0, sysCol]
    · -- Each `R (a + 1)` (`a : Fin q`) contains exactly one parity column.
      intro a
      have ha0 : ¬ (a.val + 1 = 0) := by omega
      have ha1 : a.val + 1 ≤ q := by have := a.isLt; omega
      have hidx : (⟨a.val + 1 - 1, by omega⟩ : Fin q) = a := Fin.ext (by simp)
      simp only [R, ha0, ha1, ↓reduceDIte, hidx]
      let w := (vOf T.1 a, T.2.1 * ξ a + T.2.2)
      suffices hfilt : (Rw a).filter (fun c => s ≤ c.val) = {parCol (some w)} by
        rw [hfilt, Finset.card_singleton]
      ext c
      simp only [Rw, Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨i', _, rfl⟩, hge⟩
        · rfl
        · exfalso; have := i'.isLt; dsimp [sysCol] at hge; omega
      · rintro rfl
        exact ⟨Or.inl rfl, by simp [parCol]⟩
    · -- `R (q + 1)` contains the all-ones global parity column `parCol none`.
      have hcol_par_none : colVec (sysMatrix P) (parCol none) = fun _ => 1 := by
        ext ℓ
        have hnotlt : ¬ s + (parEquiv none).val < s := by omega
        have hsub : (⟨s + (parEquiv none).val - s, by omega⟩ : Fin (q ^ d * m + 1)) = parEquiv none :=
          Fin.ext (Nat.add_sub_cancel_left s _)
        simp [colVec, sysMatrix, parCol, hnotlt, hsub, P]
      refine ⟨parCol none, ?_, by simp [parCol], hcol_par_none⟩
      have hne0 : ¬ (q + 1 = 0) := by omega
      have hnotle : ¬ (q + 1 ≤ q) := by omega
      simp [R, Rlast, hne0, hnotle]

/-- Helper: given a finite field `F` of cardinality `q ≥ 3`, `d ≥ 1`, and an admissible `m ≥ 1`,
construct a systematic binary `(q + 2)`-server PIR code of dimension `s ≤ sMax q d m` and
redundancy `r = q^d * m + 1`, with singleton recovery plus `q` single-parity recoveries. -/
theorem lifted_ag_finite_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q d m s : ℕ} (hq_card : Fintype.card F = q) (hq : 3 ≤ q) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≡ 1 [MOD q - 1])
    (hs1 : 1 ≤ s) (hs : s ≤ sMax q d m) :
    ∃ P : Matrix (Fin s) (Fin (q ^ d * m + 1)) (ZMod 2),
      IsPirCode s (s + (q ^ d * m + 1)) (q + 2) (sysMatrix P) ∧
      HasSingletonAndSingleParities P q := by
  rcases lifted_ag_finite_field_joint hq_card hq hd hm hprimes hs1 hs with ⟨P, hjoint⟩
  exact ⟨P, hjoint.isPirCode, hjoint.hasSingletonAndSingleParities⟩

/-- Remark~\ref{rem:joint} (Joint recovery-set form of Theorem 1): under the hypotheses of
`theorem1_finite`, the `q + 2` pairwise disjoint recovery sets of each bit can be chosen as the
bit itself, `q` single-parity sets, and one set containing the all-ones global parity column. -/
theorem theorem1_finite_joint {q d m s : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≡ 1 [MOD q - 1])
    (hs1 : 1 ≤ s) (hs : s ≤ sMax q d m) :
    ∃ P : Matrix (Fin s) (Fin (q ^ d * m + 1)) (ZMod 2),
      HasJointSingleParitiesAndGlobal P q := by
  rw [isPrimePow_nat_iff] at hq_pp
  rcases hq_pp with ⟨p, n, hp, hn, hpn⟩
  have : Fact p.Prime := ⟨hp⟩
  letI : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega), hpn]
  exact lifted_ag_finite_field_joint hcard hq hd hm hprimes hs1 hs

/-- Theorem 1 (Finite construction): For every prime power `q ≥ 3`, `d ≥ 1`, and admissible `m ≥ 1`,
every dimension `1 ≤ s ≤ sMax q d m` admits an explicit systematic binary `(q + 2)`-server PIR code
of redundancy `r = q^d * m + 1` with singleton recovery and `q` single-parity recoveries. -/
theorem theorem1_finite {q d m s : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≡ 1 [MOD q - 1])
    (hs1 : 1 ≤ s) (hs : s ≤ sMax q d m) :
    ∃ P : Matrix (Fin s) (Fin (q ^ d * m + 1)) (ZMod 2),
      IsPirCode s (s + (q ^ d * m + 1)) (q + 2) (sysMatrix P) ∧
      HasSingletonAndSingleParities P q := by
  rw [isPrimePow_nat_iff] at hq_pp
  rcases hq_pp with ⟨p, n, hp, hn, hpn⟩
  have : Fact p.Prime := ⟨hp⟩
  letI : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega), hpn]
  exact lifted_ag_finite_field hcard hq hd hm hprimes hs1 hs

/-- Corollary of Theorem 1 (finite): `r_pir s (q + 2) ≤ q^d * m + 1`. -/
lemma r_pir_le_of_theorem1 {q d m s : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hm : 1 ≤ m) (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≡ 1 [MOD q - 1])
    (hs1 : 1 ≤ s) (hs : s ≤ sMax q d m) :
    r_pir s (q + 2) ≤ q ^ d * m + 1 := by
  rcases theorem1_finite hq_pp hq hd hm hprimes hs1 hs with ⟨P, hpir, _⟩
  have hle := r_pir_le_of_pirCode (sysMatrix P) hpir
  omega

/-! ### Theorem 1 (Asymptotic upper bounds) -/

/-- Step 4 of Theorem 1: for every prime power `q ≥ 3` and every `ε > 0`, eventually
`r_pir s (q + 2) / √s ≤ (1 + ε) √(q(q - 1))`. -/
theorem theorem1_eventually_bound {q : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in Filter.atTop,
      (r_pir s (q + 2) : ℝ) / Real.sqrt s ≤ (1 + ε) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) := by
  -- Work with `ε' = min ε (1/2) ∈ (0, 1)`.
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  -- Choose `d ≥ 1` large enough that `√(q^d / (q^d - 1)) < 1 + ε' / 3`.
  have hex_d : ∃ d : ℕ, 1 ≤ d ∧ Real.sqrt ((q ^ d : ℝ) / ((q ^ d : ℝ) - 1)) < 1 + ε' / 3 := by
    let target : ℝ := 1 + ε' / 3
    have ht_gt : 1 < target := by dsimp only [target]; linarith
    have htsq_gt : 1 < target ^ 2 := by nlinarith
    -- Need `q^d / (q^d - 1) < target^2`, i.e. `target^2 / (target^2 - 1) < q^d`.
    let B : ℕ := Nat.ceil (target ^ 2 / (target ^ 2 - 1)) + 1
    let d : ℕ := max 1 B
    refine ⟨d, le_max_left _ _, ?_⟩
    have hqd_ge : (d : ℝ) < (q : ℝ) ^ d := by
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hnat : d < q ^ d := by
        calc d < 2 ^ d := Nat.lt_two_pow_self
          _ ≤ q ^ d := Nat.pow_le_pow_left (by omega) d
      exact_mod_cast hnat
    have hB_le : (B : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_max_right 1 B)
    have hqd_gt : target ^ 2 / (target ^ 2 - 1) < (q : ℝ) ^ d := by
      have hceil := Nat.le_ceil (target ^ 2 / (target ^ 2 - 1))
      have : (B : ℝ) = (Nat.ceil (target ^ 2 / (target ^ 2 - 1)) : ℝ) + 1 := by simp [B]
      linarith
    have hqd_gt1 : (1 : ℝ) < (q : ℝ) ^ d := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_max_left 1 B)
      linarith
    have hratio : (q : ℝ) ^ d / ((q : ℝ) ^ d - 1) < target ^ 2 := by
      rw [div_lt_iff₀ (by linarith : 0 < (q : ℝ) ^ d - 1)]
      rw [div_lt_iff₀ (by linarith : 0 < target ^ 2 - 1)] at hqd_gt
      nlinarith
    calc Real.sqrt ((q ^ d : ℝ) / ((q ^ d : ℝ) - 1))
        < Real.sqrt (target ^ 2) := Real.sqrt_lt_sqrt (div_nonneg (by positivity) (by linarith)) hratio
      _ = target := Real.sqrt_sq (by linarith)
  rcases hex_d with ⟨d, hd, hsqrt_d⟩
  -- Two distinct primes `p₁, p₂ ≡ 1 [MOD q - 1]`.
  rcases lemma1_two_distinct_primes hq with ⟨p₁, p₂, hp₁, hp₂, hne_p, hmod₁, hmod₂⟩
  -- Apply Lemma 2 with `η = ε' / 3`.
  rcases lemma2_two_prime_density hp₁ hp₂ hne_p (by linarith : 0 < ε' / 3) with ⟨x₀, hx₀_pos, hdens⟩
  have hq_pos : (0 : ℝ) < ((q * (q - 1) : ℕ) : ℝ) := by
    have : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hqd_ge3 : 3 ≤ q ^ d := by
    calc 3 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd
  have hQ_pos : (0 : ℝ) < ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) := by
    have : 0 < q ^ d * (q ^ d - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  -- Choose `S₀` large enough so that `x ≥ x₀` and `1 / √s ≤ (2/9) ε' √(q(q-1))`.
  let c_err : ℝ := (2 / 9) * ε' * Real.sqrt ((q * (q - 1) : ℕ) : ℝ)
  have hc_pos : 0 < c_err := by positivity
  let S₁ : ℕ := Nat.ceil (x₀ ^ 2 * ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) / ((q * (q - 1) : ℕ) : ℝ)) + 1
  let S₂ : ℕ := Nat.ceil ((1 / c_err) ^ 2) + 1
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (max S₁ S₂), fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hsS1 : S₁ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hsS2 : S₂ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  let x : ℝ := Real.sqrt (((q * (q - 1) : ℕ) : ℝ) * (s : ℝ) / ((q ^ d * (q ^ d - 1) : ℕ) : ℝ))
  have hx_ge : x₀ ≤ x := by
    have hsq : x₀ ^ 2 ≤ ((q * (q - 1) : ℕ) : ℝ) * (s : ℝ) / ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) := by
      have h1 : x₀ ^ 2 * ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) / ((q * (q - 1) : ℕ) : ℝ) ≤ (s : ℝ) := by
        have hceil := Nat.le_ceil (x₀ ^ 2 * ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) / ((q * (q - 1) : ℕ) : ℝ))
        have hs1r : (S₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsS1
        have : (S₁ : ℝ) = (Nat.ceil (x₀ ^ 2 * ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) / ((q * (q - 1) : ℕ) : ℝ)) : ℝ) + 1 := by simp [S₁]
        linarith
      rw [div_le_iff₀ hq_pos] at h1
      rw [le_div_iff₀ hQ_pos]
      linarith
    calc x₀ = Real.sqrt (x₀ ^ 2) := (Real.sqrt_sq (le_of_lt hx₀_pos)).symm
      _ ≤ x := Real.sqrt_le_sqrt hsq
  rcases hdens x hx_ge with ⟨a, b, hlo, hhi⟩
  let m : ℕ := p₁ ^ a * p₂ ^ b
  have hm_pos : 1 ≤ m := Nat.mul_pos (pow_pos hp₁.pos a) (pow_pos hp₂.pos b)
  have hm_real : (m : ℝ) = (p₁ : ℝ) ^ a * (p₂ : ℝ) ^ b := by simp [m]
  have hm_primes : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≡ 1 [MOD q - 1] := by
    intro p hp hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have := hp.dvd_of_dvd_pow h1
      rwa [(Nat.prime_dvd_prime_iff_eq hp hp₁).mp this]
    · have := hp.dvd_of_dvd_pow h2
      rwa [(Nat.prime_dvd_prime_iff_eq hp hp₂).mp this]
  -- Verify `s ≤ sMax q d m`.
  have hs_le_sMax : s ≤ sMax q d m := by
    -- First show `q(q-1) ∣ q^d(q^d - 1)`.
    have hlines_eq : (q * (q - 1)) ∣ (q ^ d * (q ^ d - 1)) := by
      have h1 : q ∣ q ^ d := dvd_pow_self q (by omega)
      have h2 : q - 1 ∣ q ^ d - 1 := by
        simpa using Nat.sub_dvd_pow_sub_pow q 1 d
      exact mul_dvd_mul h1 h2
    have hsMax_mul : sMax q d m * (q * (q - 1)) = q ^ d * (q ^ d - 1) * m ^ 2 := by
      unfold sMax
      rw [mul_right_comm, Nat.div_mul_cancel hlines_eq]
    have hreal_ineq : ((q * (q - 1) : ℕ) : ℝ) * (s : ℝ) ≤
        ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) * (m : ℝ) ^ 2 := by
      have hxsq : x ^ 2 = ((q * (q - 1) : ℕ) : ℝ) * (s : ℝ) / ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hxm : x ^ 2 ≤ (m : ℝ) ^ 2 := by
        rw [hm_real]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hlo 2
      rw [hxsq, div_le_iff₀ hQ_pos] at hxm
      linarith
    have hnat_ineq : q * (q - 1) * s ≤ q ^ d * (q ^ d - 1) * m ^ 2 := by
      exact_mod_cast hreal_ineq
    rw [← hsMax_mul] at hnat_ineq
    have hqq_pos : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.le_of_mul_le_mul_left (by linarith) hqq_pos
  -- Apply Theorem 1 finite bound.
  have hr_le : r_pir s (q + 2) ≤ q ^ d * m + 1 :=
    r_pir_le_of_theorem1 hq_pp hq hd hm_pos hm_primes hs1 hs_le_sMax
  have hr_real : (r_pir s (q + 2) : ℝ) ≤ (q : ℝ) ^ d * (m : ℝ) + 1 := by exact_mod_cast hr_le
  -- Bound `(q^d * m + 1) / √s`.
  have hqd_sub : ((q ^ d - 1 : ℕ) : ℝ) = (q : ℝ) ^ d - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q ^ d), Nat.cast_pow, Nat.cast_one]
  have hqdm : (q : ℝ) ^ d * (m : ℝ) ≤ (1 + ε' / 3) ^ 2 * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) := by
    have hx_eq : (q : ℝ) ^ d * x =
        Real.sqrt ((q : ℝ) ^ d / ((q : ℝ) ^ d - 1)) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) := by
      have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := by positivity
      have hqd1_pos : (0 : ℝ) < (q : ℝ) ^ d - 1 := by
        have : (3 : ℝ) ≤ (q : ℝ) ^ d := by exact_mod_cast hqd_ge3
        linarith
      have hQ_cast : ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) = (q : ℝ) ^ d * ((q : ℝ) ^ d - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, hqd_sub]
      rw [← Real.sqrt_mul (div_nonneg (le_of_lt hqd_pos) (le_of_lt hqd1_pos)),
          ← Real.sqrt_mul (by positivity)]
      have hlhs : (q : ℝ) ^ d * x = Real.sqrt (((q : ℝ) ^ d) ^ 2 *
          (((q * (q - 1) : ℕ) : ℝ) * (s : ℝ) / ((q ^ d * (q ^ d - 1) : ℕ) : ℝ))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hqd_pos)]
      rw [hlhs, hQ_cast]
      congr 1
      field_simp
    calc (q : ℝ) ^ d * (m : ℝ)
        ≤ (q : ℝ) ^ d * ((1 + ε' / 3) * x) := by
          rw [hm_real]; exact mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = (1 + ε' / 3) * ((q : ℝ) ^ d * x) := by ring
      _ = (1 + ε' / 3) * (Real.sqrt ((q : ℝ) ^ d / ((q : ℝ) ^ d - 1)) *
            Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ)) := by rw [hx_eq]
      _ ≤ (1 + ε' / 3) * ((1 + ε' / 3) *
            Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ)) := by
          have h1 : Real.sqrt ((q : ℝ) ^ d / ((q : ℝ) ^ d - 1)) ≤ 1 + ε' / 3 := le_of_lt hsqrt_d
          have h2 : Real.sqrt ((q : ℝ) ^ d / ((q : ℝ) ^ d - 1)) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) ≤
              (1 + ε' / 3) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (1 + ε' / 3) ^ 2 * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) := by ring
  have h1_div : 1 / Real.sqrt (s : ℝ) ≤ c_err := by
    have hsq : (1 / c_err) ^ 2 ≤ (s : ℝ) := by
      have hceil := Nat.le_ceil ((1 / c_err) ^ 2)
      have hs2r : (S₂ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsS2
      have : (S₂ : ℝ) = (Nat.ceil ((1 / c_err) ^ 2) : ℝ) + 1 := by simp [S₂]
      linarith
    have hsqrt_le : 1 / c_err ≤ Real.sqrt (s : ℝ) := by
      calc 1 / c_err = Real.sqrt ((1 / c_err) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (s : ℝ) := Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hs_pos)]
    rw [div_le_iff₀ hc_pos] at hsqrt_le
    linarith
  have hsq_bound : (1 + ε' / 3) ^ 2 + (2 / 9) * ε' ≤ 1 + ε' := by nlinarith
  have hsqrt_s_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
  calc (r_pir s (q + 2) : ℝ) / Real.sqrt (s : ℝ)
      ≤ ((q : ℝ) ^ d * (m : ℝ) + 1) / Real.sqrt (s : ℝ) :=
        div_le_div_of_nonneg_right hr_real (le_of_lt hsqrt_s_pos)
    _ = ((q : ℝ) ^ d * (m : ℝ)) / Real.sqrt (s : ℝ) + 1 / Real.sqrt (s : ℝ) := add_div _ _ _
    _ ≤ (1 + ε' / 3) ^ 2 * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) + c_err := by
        have hdiv : ((q : ℝ) ^ d * (m : ℝ)) / Real.sqrt (s : ℝ) ≤
            (1 + ε' / 3) ^ 2 * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) := by
          rw [div_le_iff₀ hsqrt_s_pos]; exact hqdm
        linarith
    _ = ((1 + ε' / 3) ^ 2 + (2 / 9) * ε') * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) := by
        simp only [c_err]; ring
    _ ≤ (1 + ε') * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hsq_bound (Real.sqrt_nonneg _)
    _ ≤ (1 + ε) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Theorem 1(1): For every prime power `q ≥ 3`,
`limsup_{s → ∞} r_PIR(s, q + 2) / √s ≤ √(q(q - 1))`. -/
theorem theorem1_limsup_q_add_2 {q : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q) :
    Filter.limsup (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) Filter.atTop ≤
      Real.sqrt ((q * (q - 1) : ℕ) : ℝ) := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun s => by positivity)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hq_pos : 0 < Real.sqrt ((q * (q - 1) : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    have : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  let ε := δ / Real.sqrt ((q * (q - 1) : ℕ) : ℝ)
  have hε : 0 < ε := div_pos hδ hq_pos
  have hev := theorem1_eventually_bound hq_pp hq hε
  have hlim : Filter.limsup (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) Filter.atTop ≤
      (1 + ε) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) :=
    Filter.limsup_le_of_le hcob hev
  have hval : (1 + ε) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) =
      Real.sqrt ((q * (q - 1) : ℕ) : ℝ) + δ := by
    simp only [ε]; field_simp
  linarith

/-- Theorem 1(2): For every odd prime power `q ≥ 3`,
`limsup_{s → ∞} r_PIR(s, q + 3) / √s = limsup_{s → ∞} r_PIR(s, q + 2) / √s ≤ √(q(q - 1))`. -/
theorem theorem1_limsup_q_add_3 {q : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q) (hodd : Odd q) :
    Filter.limsup (fun s : ℕ => (r_pir s (q + 3) : ℝ) / Real.sqrt s) Filter.atTop =
      Filter.limsup (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) Filter.atTop ∧
    Filter.limsup (fun s : ℕ => (r_pir s (q + 3) : ℝ) / Real.sqrt s) Filter.atTop ≤
      Real.sqrt ((q * (q - 1) : ℕ) : ℝ) := by
  have hev_eq : ∀ᶠ s : ℕ in Filter.atTop,
      (r_pir s (q + 3) : ℝ) / Real.sqrt s =
        (r_pir s (q + 2) : ℝ) / Real.sqrt s + 1 / Real.sqrt s := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun s hs => ?_⟩
    rcases hodd with ⟨m, rfl⟩
    have hid := (even_server_identity (s := s) (t := m + 2) hs (by omega)).2
    have h1 : 2 * (m + 2) = 2 * m + 1 + 3 := by omega
    have h2 : 2 * m + 1 + 3 - 1 = 2 * m + 1 + 2 := by omega
    rw [h1, h2] at hid
    rw [hid, Nat.cast_add, Nat.cast_one, add_div]
  -- `1 / √s → 0`, so adding `1 / √s` does not change `limsup`.
  have htend0 : Filter.Tendsto (fun s : ℕ => (1 : ℝ) / Real.sqrt s) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil ((1 / ε) ^ 2) + 1, fun s hs => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hsq : (1 / ε) ^ 2 < (s : ℝ) := by
      have h1 := Nat.le_ceil ((1 / ε) ^ 2)
      have h2 : ((Nat.ceil ((1 / ε) ^ 2) + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      push_cast at h2; linarith
    have hs_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (by linarith [sq_nonneg (1 / ε)])
    have hlt : 1 / ε < Real.sqrt (s : ℝ) := by
      calc 1 / ε = Real.sqrt ((1 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt (s : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rw [div_lt_iff₀ hs_pos]
    rw [div_lt_iff₀ hε] at hlt
    linarith
  have hcob2 : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun s => by positivity)
  have hcob3 : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun s : ℕ => (r_pir s (q + 3) : ℝ) / Real.sqrt s) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun s => by positivity)
  have hbdd2 : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) := by
    refine ⟨2 * Real.sqrt ((q * (q - 1) : ℕ) : ℝ), ?_⟩
    rw [Filter.eventually_map]
    exact (theorem1_eventually_bound hq_pp hq (ε := 1) one_pos).mono fun s hs => by linarith
  have hbdd3 : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun s : ℕ => (r_pir s (q + 3) : ℝ) / Real.sqrt s) := by
    refine ⟨2 * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) + 1, ?_⟩
    rw [Filter.eventually_map]
    have h1 := theorem1_eventually_bound hq_pp hq (ε := 1) one_pos
    filter_upwards [hev_eq, h1, Filter.eventually_ge_atTop 1] with s heq hle hs1
    rw [heq]
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hs1)
    have hdiv1 : 1 / Real.sqrt (s : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt1 (by linarith)
    linarith
  have hle32 : Filter.limsup (fun s : ℕ => (r_pir s (q + 3) : ℝ) / Real.sqrt s) Filter.atTop ≤
      Filter.limsup (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) Filter.atTop := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hsmall : ∀ᶠ s : ℕ in Filter.atTop, (1 : ℝ) / Real.sqrt s ≤ ε / 2 := by
      have := (Metric.tendsto_atTop.mp htend0) (ε / 2) (by linarith)
      rcases this with ⟨N, hN⟩
      rw [Filter.eventually_atTop]
      refine ⟨N, fun s hs => ?_⟩
      have h1 := hN s hs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact le_of_lt h1
    have hlt2 : Filter.limsup (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) Filter.atTop <
        Filter.limsup (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) Filter.atTop + ε / 2 := by linarith
    have hev2 : ∀ᶠ s : ℕ in Filter.atTop,
        (r_pir s (q + 2) : ℝ) / Real.sqrt s <
          Filter.limsup (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) Filter.atTop + ε / 2 :=
      Filter.eventually_lt_of_limsup_lt hlt2 hbdd2
    have hle_ev : ∀ᶠ s : ℕ in Filter.atTop,
        (r_pir s (q + 3) : ℝ) / Real.sqrt s ≤
          Filter.limsup (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) Filter.atTop + ε := by
      filter_upwards [hev_eq, hsmall, hev2] with s heq hs h2
      linarith
    exact Filter.limsup_le_of_le hcob3 hle_ev
  have hle23 : Filter.limsup (fun s : ℕ => (r_pir s (q + 2) : ℝ) / Real.sqrt s) Filter.atTop ≤
      Filter.limsup (fun s : ℕ => (r_pir s (q + 3) : ℝ) / Real.sqrt s) Filter.atTop := by
    apply Filter.limsup_le_limsup _ hcob2 hbdd3
    filter_upwards [hev_eq] with s heq
    have : 0 ≤ (1 : ℝ) / Real.sqrt s := by positivity
    linarith
  have heq_lim := le_antisymm hle32 hle23
  exact ⟨heq_lim, heq_lim.le.trans (theorem1_limsup_q_add_2 hq_pp hq)⟩

/-! ### Corollary 1: Explicit Finite-Sample Bound for `k ∈ {5, 6}` -/

/-- Corollary 1 (`cor:k5-finite`): For every integer `s ≥ 1`,
`r_PIR(s, 5) ≤ √(6s) + (6 + 3√6/4) s^(1/4) + 1` and `r_PIR(s, 6) = r_PIR(s, 5) + 1`. -/
theorem corollary1_k5_finite {s : ℕ} (hs : 1 ≤ s) :
    (r_pir s 5 : ℝ) ≤
      Real.sqrt (6 * (s : ℝ)) + (6 + 3 * Real.sqrt 6 / 4) * (s : ℝ) ^ ((1 : ℝ) / 4) + 1 ∧
    r_pir s 6 = r_pir s 5 + 1 := by
  refine ⟨?_, ?_⟩
  · have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hs14_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast hs) (by norm_num)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog_nonneg : 0 ≤ Real.log ((s : ℝ) ^ ((1 : ℝ) / 4)) / Real.log 3 :=
      div_nonneg (Real.log_nonneg hs14_ge1) (le_of_lt hlog3_pos)
    let d : ℕ := Nat.floor (Real.log ((s : ℝ) ^ ((1 : ℝ) / 4)) / Real.log 3) + 1
    have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
    let Q : ℕ := 3 ^ d
    have hQ_ge3 : 3 ≤ Q := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    have hQ_lo : (s : ℝ) ^ ((1 : ℝ) / 4) < (Q : ℝ) := by
      have hlt : Real.log ((s : ℝ) ^ ((1 : ℝ) / 4)) / Real.log 3 < (d : ℝ) := by
        simpa [d] using Nat.lt_floor_add_one (Real.log ((s : ℝ) ^ ((1 : ℝ) / 4)) / Real.log 3)
      rw [div_lt_iff₀ hlog3_pos] at hlt
      have hexp := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log (by positivity)] at hexp
      have hQr : Real.exp ((d : ℝ) * Real.log 3) = (Q : ℝ) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]; simp [Q]
      rwa [hQr] at hexp
    have hQ_hi : (Q : ℝ) ≤ 3 * (s : ℝ) ^ ((1 : ℝ) / 4) := by
      have hle : ((d - 1 : ℕ) : ℝ) ≤ Real.log ((s : ℝ) ^ ((1 : ℝ) / 4)) / Real.log 3 := by
        simpa [d] using Nat.floor_le hlog_nonneg
      rw [le_div_iff₀ hlog3_pos] at hle
      have hexp := Real.exp_le_exp.mpr hle
      rw [Real.exp_log (by positivity)] at hexp
      have h3pow : Real.exp (((d - 1 : ℕ) : ℝ) * Real.log 3) = (3 : ℝ) ^ (d - 1) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      rw [h3pow] at hexp
      have hQ_eq : (Q : ℝ) = 3 * (3 : ℝ) ^ (d - 1) := by
        have : 3 ^ d = 3 * 3 ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
        exact_mod_cast this
      rw [hQ_eq]
      linarith
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hQ1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
      have hQ3r : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge3
      linarith
    let m₀ : ℝ := Real.sqrt (6 * (s : ℝ) / ((Q : ℝ) * ((Q : ℝ) - 1)))
    have hm0_nonneg : 0 ≤ m₀ := Real.sqrt_nonneg _
    let c := Nat.ceil m₀
    let m : ℕ := if Odd c then c else c + 1
    have hm_odd : Odd m := by
      by_cases hc : Odd c
      · simp [m, hc]
      · simp only [m, hc, ↓reduceIte]
        rcases Nat.not_odd_iff_even.mp hc with ⟨t, ht⟩
        exact ⟨t, by omega⟩
    have hm_pos : 1 ≤ m := by
      rcases hm_odd with ⟨t, ht⟩; omega
    have hm_ge : m₀ ≤ (m : ℝ) := by
      have hc_ge : m₀ ≤ (c : ℝ) := Nat.le_ceil m₀
      by_cases hc : Odd c
      · simp [m, hc, hc_ge]
      · simp only [m, hc, ↓reduceIte, Nat.cast_add, Nat.cast_one]; linarith
    have hm_lt : (m : ℝ) < m₀ + 2 := by
      have hc_lt : (c : ℝ) < m₀ + 1 := Nat.ceil_lt_add_one hm0_nonneg
      by_cases hc : Odd c
      · simp only [m, hc, ↓reduceIte]; linarith
      · simp only [m, hc, ↓reduceIte, Nat.cast_add, Nat.cast_one]; linarith
    have hm_primes : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≡ 1 [MOD 3 - 1] := by
      intro p hp hdvd
      have hp_odd : Odd p := by
        rcases hm_odd with ⟨t, ht⟩
        by_contra hnot
        have h2 : 2 ∣ p := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
        have h2m : 2 ∣ m := dvd_trans h2 hdvd
        omega
      rcases hp_odd with ⟨u, hu⟩
      change p % 2 = 1 % 2
      omega
    -- Verify `s ≤ sMax 3 d m`.
    have hs_le : s ≤ sMax 3 d m := by
      have h6_dvd : 6 ∣ Q * (Q - 1) := by
        have h3 : 3 ∣ Q := dvd_pow_self 3 (by omega)
        have h2 : 2 ∣ Q - 1 := by
          have : 3 - 1 ∣ 3 ^ d - 1 := by simpa using Nat.sub_dvd_pow_sub_pow 3 1 d
          exact this
        exact mul_dvd_mul h3 h2
      have hsMax_eq : sMax 3 d m * 6 = Q * (Q - 1) * m ^ 2 := by
        unfold sMax
        change (Q * (Q - 1)) / 6 * m ^ 2 * 6 = Q * (Q - 1) * m ^ 2
        rw [mul_right_comm, Nat.div_mul_cancel h6_dvd]
      have hreal : 6 * (s : ℝ) ≤ (Q : ℝ) * ((Q : ℝ) - 1) * (m : ℝ) ^ 2 := by
        have hsq : m₀ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hm0_nonneg hm_ge 2
        have hm0_sq : m₀ ^ 2 = 6 * (s : ℝ) / ((Q : ℝ) * ((Q : ℝ) - 1)) :=
          Real.sq_sqrt (by positivity)
        rw [hm0_sq, div_le_iff₀ (mul_pos hQ_pos hQ1_pos)] at hsq
        linarith
      have hQ1_cast : ((Q * (Q - 1) * m ^ 2 : ℕ) : ℝ) = (Q : ℝ) * ((Q : ℝ) - 1) * (m : ℝ) ^ 2 := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, Nat.cast_pow]
        simp [Q]
      have hnat : 6 * s ≤ Q * (Q - 1) * m ^ 2 := by
        exact_mod_cast (hQ1_cast ▸ hreal)
      omega
    have h3_pp : IsPrimePow 3 := (by decide : Nat.Prime 3).isPrimePow
    have hr_le : r_pir s 5 ≤ Q * m + 1 :=
      r_pir_le_of_theorem1 (q := 3) h3_pp (by omega) hd hm_pos hm_primes hs hs_le
    have hr_real : (r_pir s 5 : ℝ) ≤ (Q : ℝ) * (m : ℝ) + 1 := by exact_mod_cast hr_le
    -- `√(Q / (Q - 1)) ≤ 1 + 3 / (4 Q)`.
    have hsqrt_Q : Real.sqrt ((Q : ℝ) / ((Q : ℝ) - 1)) ≤ 1 + 3 / (4 * (Q : ℝ)) := by
      have hQ3r : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge3
      have hsq : (Q : ℝ) / ((Q : ℝ) - 1) ≤ (1 + 3 / (4 * (Q : ℝ))) ^ 2 := by
        rw [div_le_iff₀ hQ1_pos]
        have hQ_ne : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos
        field_simp
        nlinarith
      calc Real.sqrt ((Q : ℝ) / ((Q : ℝ) - 1))
          ≤ Real.sqrt ((1 + 3 / (4 * (Q : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 + 3 / (4 * (Q : ℝ)) := Real.sqrt_sq (by positivity)
    -- `Q * m₀ = √(6s) * √(Q / (Q - 1))`.
    have hQm0 : (Q : ℝ) * m₀ = Real.sqrt (6 * (s : ℝ)) * Real.sqrt ((Q : ℝ) / ((Q : ℝ) - 1)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hlhs : (Q : ℝ) * m₀ = Real.sqrt ((Q : ℝ) ^ 2 * (6 * (s : ℝ) / ((Q : ℝ) * ((Q : ℝ) - 1)))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hQ_pos)]
      rw [hlhs]
      congr 1
      field_simp
    -- `√(6s) / Q < √6 * s^(1/4)`.
    have hs12_eq : Real.sqrt (s : ℝ) = (s : ℝ) ^ ((1 : ℝ) / 4) * (s : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos]
      norm_num
    have hsqrt6s : Real.sqrt (6 * (s : ℝ)) = Real.sqrt 6 * ((s : ℝ) ^ ((1 : ℝ) / 4) * (s : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [Real.sqrt_mul (by norm_num), hs12_eq]
    have hdiv_Q : Real.sqrt (6 * (s : ℝ)) * (3 / (4 * (Q : ℝ))) ≤
        (3 * Real.sqrt 6 / 4) * (s : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [hsqrt6s]
      have hle_div : (s : ℝ) ^ ((1 : ℝ) / 4) / (Q : ℝ) ≤ 1 := by
        rw [div_le_one hQ_pos]; exact le_of_lt hQ_lo
      have hrearr : Real.sqrt 6 * ((s : ℝ) ^ ((1 : ℝ) / 4) * (s : ℝ) ^ ((1 : ℝ) / 4)) * (3 / (4 * (Q : ℝ))) =
          (3 * Real.sqrt 6 / 4) * (s : ℝ) ^ ((1 : ℝ) / 4) * ((s : ℝ) ^ ((1 : ℝ) / 4) / (Q : ℝ)) := by
        field_simp
      rw [hrearr]
      have hnn : 0 ≤ (3 * Real.sqrt 6 / 4) * (s : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      nlinarith
    calc (r_pir s 5 : ℝ)
        ≤ (Q : ℝ) * (m : ℝ) + 1 := hr_real
      _ ≤ (Q : ℝ) * (m₀ + 2) + 1 := by nlinarith
      _ = (Q : ℝ) * m₀ + 2 * (Q : ℝ) + 1 := by ring
      _ = Real.sqrt (6 * (s : ℝ)) * Real.sqrt ((Q : ℝ) / ((Q : ℝ) - 1)) + 2 * (Q : ℝ) + 1 := by rw [hQm0]
      _ ≤ Real.sqrt (6 * (s : ℝ)) * (1 + 3 / (4 * (Q : ℝ))) + 2 * (3 * (s : ℝ) ^ ((1 : ℝ) / 4)) + 1 := by
          have h1 : Real.sqrt (6 * (s : ℝ)) * Real.sqrt ((Q : ℝ) / ((Q : ℝ) - 1)) ≤
              Real.sqrt (6 * (s : ℝ)) * (1 + 3 / (4 * (Q : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt_Q (Real.sqrt_nonneg _)
          linarith
      _ = Real.sqrt (6 * (s : ℝ)) + Real.sqrt (6 * (s : ℝ)) * (3 / (4 * (Q : ℝ))) +
            6 * (s : ℝ) ^ ((1 : ℝ) / 4) + 1 := by ring
      _ ≤ Real.sqrt (6 * (s : ℝ)) + (3 * Real.sqrt 6 / 4) * (s : ℝ) ^ ((1 : ℝ) / 4) +
            6 * (s : ℝ) ^ ((1 : ℝ) / 4) + 1 := by linarith
      _ = Real.sqrt (6 * (s : ℝ)) + (6 + 3 * Real.sqrt 6 / 4) * (s : ℝ) ^ ((1 : ℝ) / 4) + 1 := by ring
  · exact (even_server_identity (s := s) (t := 3) hs (by omega)).2

end InfoTheory.PaperProofs.LiftedAffinePirCodes
