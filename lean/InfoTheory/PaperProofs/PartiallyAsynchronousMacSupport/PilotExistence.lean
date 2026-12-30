import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CitedInputs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.PilotDecoding

/-!
# Existence of Deterministic Color-Indexed Sparse Pilots via McDiarmid (Theorem 1, Appendix A)

Using `McDiarmid1989Input` and `PilotDecoding.lean`, proves the existence of deterministic
sparse pilot masks `A₁, A₂ ⊆ Fin n` (`|Aᵢ| ≤ 2 ρ n`), pilot symbols `π₁, π₂`, and a
Condorcet pairwise-likelihood pilot decoder `pilDec` that identifies `(d₁, d₂, χ₁, χ₂)`
with exponentially small error uniformly over all data codewords and all delays `d₁, d₂ ≤ D`.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Single-phase pilot draw for `(mask₁, sym₁, mask₂, sym₂)` with `C` colors over 3-symbol alphabets. -/
abbrev PhasePilotDraw (C : ℕ) := (Bool × (Fin C → Fin 3)) × (Bool × (Fin C → Fin 3))

/-- Distribution of a single phase's pilot draw: independent `Bern(ρ)` masks and uniform `Fin 3` symbols. -/
noncomputable def phasePilotDist (C : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ProbDist (PhasePilotDraw C) :=
  ((ProbDist.bernoulli ρ hρ0 hρ1).prod (ProbDist.uniform (α := Fin C → Fin 3))).prod
    ((ProbDist.bernoulli ρ hρ0 hρ1).prod (ProbDist.uniform (α := Fin C → Fin 3)))

/-- Map a 3-symbol index `Fin 3` to `{a₁, a₁', a₂}` in `X`. -/
def sym3 {X : Type*} (x₀ x₁ x₂ : X) : Fin 3 → X
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂

/-- Hypothesis `(d₁, d₂, χ₁, χ₂)` for pilot identification. -/
abbrev PilotHyp (D C : ℕ) := Fin (D + 1) × Fin (D + 1) × Fin C × Fin C

/-- Whether time `t ∈ [D, n)` is pilot-marked for both users under hypothesis `H = (d₁, d₂, χ₁, χ₂)`. -/
def isMarkedAt {n D C : ℕ} (ω : Fin n → PhasePilotDraw C) (H : PilotHyp D C)
    (t : ℕ) (htD : D ≤ t) (htn : t < n) : Prop :=
  let p₁ : Fin n := ⟨t - H.1.val, by omega⟩
  let p₂ : Fin n := ⟨t - H.2.1.val, by omega⟩
  (ω p₁).1.1 = true ∧ (ω p₂).2.1 = true

instance {n D C : ℕ} (ω : Fin n → PhasePilotDraw C) (H : PilotHyp D C)
    (t : ℕ) (htD : D ≤ t) (htn : t < n) : Decidable (isMarkedAt ω H t htD htn) := by
  unfold isMarkedAt; infer_instance

/-- Pilot input pair transmitted at marked time `t ∈ [D, n)` under hypothesis `H`. -/
def pilotPairAt {n D C : ℕ} (a₁ a₁' a₂ : X₁) (b₁ b₂ b₂' : X₂)
    (ω : Fin n → PhasePilotDraw C) (H : PilotHyp D C)
    (t : ℕ) (htD : D ≤ t) (htn : t < n) : X₁ × X₂ :=
  let p₁ : Fin n := ⟨t - H.1.val, by omega⟩
  let p₂ : Fin n := ⟨t - H.2.1.val, by omega⟩
  (sym3 a₁ a₁' a₂ ((ω p₁).1.2 H.2.2.1), sym3 b₁ b₂ b₂' ((ω p₂).2.2 H.2.2.2))

/-- Distinguishing coordinate predicate at time `t ∈ [D, n)` for `H ≠ H'`:
    both hypotheses mark `t` for both users, AND their pilot input pairs have distinct output distributions
    (specifically, if `(d₁, χ₁) ≠ (d₁', χ₁')`, inputs are `(a₁, b₁)` vs `(a₁', b₁)`;
    otherwise `(d₂, χ₂) ≠ (d₂', χ₂')`, inputs are `(a₂, b₂)` vs `(a₂, b₂')`). -/
def isDistinguishingAt {n D C : ℕ} (ω : Fin n → PhasePilotDraw C)
    (H H' : PilotHyp D C) (t : ℕ) (htD : D ≤ t) (htn : t < n) : Prop :=
  let p₁ : Fin n := ⟨t - H.1.val, by omega⟩
  let p₂ : Fin n := ⟨t - H.2.1.val, by omega⟩
  let p₁' : Fin n := ⟨t - H'.1.val, by omega⟩
  let p₂' : Fin n := ⟨t - H'.2.1.val, by omega⟩
  isMarkedAt ω H t htD htn ∧ isMarkedAt ω H' t htD htn ∧
  if (H.1, H.2.2.1) ≠ (H'.1, H'.2.2.1) then
    (ω p₁).1.2 H.2.2.1 = 0 ∧ (ω p₁').1.2 H'.2.2.1 = 1 ∧
    (ω p₂).2.2 H.2.2.2 = 0 ∧ (ω p₂').2.2 H'.2.2.2 = 0
  else
    (ω p₁).1.2 H.2.2.1 = 2 ∧ (ω p₁').1.2 H'.2.2.1 = 2 ∧
    (ω p₂).2.2 H.2.2.2 = 1 ∧ (ω p₂').2.2 H'.2.2.2 = 2

instance {n D C : ℕ} (ω : Fin n → PhasePilotDraw C)
    (H H' : PilotHyp D C) (t : ℕ) (htD : D ≤ t) (htn : t < n) :
    Decidable (isDistinguishingAt ω H H' t htD htn) := by
  unfold isDistinguishingAt; infer_instance

/-- Number of distinguishing pilot times in `[D, n)` for `(H, H')`. -/
def distPilotCount {n D C : ℕ} (hDn : D ≤ n) (ω : Fin n → PhasePilotDraw C)
    (H H' : PilotHyp D C) : ℕ :=
  (Finset.univ.filter (fun s : Fin (n - D) =>
    isDistinguishingAt ω H H' (D + s.val) (Nat.le_add_right D s.val) (by omega))).card

/-- Bounded-differences property of `distPilotCount`: altering a single phase `p : Fin n`
    changes `distPilotCount` by at most `4`. -/
lemma distPilotCount_bounded_diff {n D C : ℕ} (hDn : D ≤ n)
    (H H' : PilotHyp D C) (p : Fin n) (ω ω' : Fin n → PhasePilotDraw C)
    (heq : ∀ q ≠ p, ω q = ω' q) :
    |((distPilotCount hDn ω H H' : ℕ) : ℝ) - ((distPilotCount hDn ω' H H' : ℕ) : ℝ)| ≤ 4 := by
  -- Only `s : Fin (n - D)` where `D + s - H.1 = p` or `D + s - H.2.1 = p` or `D + s - H'.1 = p` or `D + s - H'.2.1 = p`
  -- can change! That is at most 4 values of `s`!
  let bad : Finset (Fin (n - D)) :=
    Finset.univ.filter (fun s : Fin (n - D) =>
      D + s.val - H.1.val = p.val ∨ D + s.val - H.2.1.val = p.val ∨
      D + s.val - H'.1.val = p.val ∨ D + s.val - H'.2.1.val = p.val)
  have hbad_le : bad.card ≤ 4 := by
    have h1 : ∀ (d : ℕ) (hd : d ≤ D),
        (Finset.univ.filter (fun s : Fin (n - D) => D + s.val - d = p.val)).card ≤ 1 := fun d hd => by
      refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ => ?_
      have h1' := (Finset.mem_filter.mp hs₁).2
      have h2' := (Finset.mem_filter.mp hs₂).2
      exact Fin.ext (by omega)
    have hsub : bad ⊆
        (Finset.univ.filter (fun s : Fin (n - D) => D + s.val - H.1.val = p.val)) ∪
        ((Finset.univ.filter (fun s : Fin (n - D) => D + s.val - H.2.1.val = p.val)) ∪
        ((Finset.univ.filter (fun s : Fin (n - D) => D + s.val - H'.1.val = p.val)) ∪
         (Finset.univ.filter (fun s : Fin (n - D) => D + s.val - H'.2.1.val = p.val)))) := by
      intro s hs; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hs ⊢
      exact hs
    have hle1 := h1 H.1.val (Nat.lt_succ_iff.mp H.1.isLt)
    have hle2 := h1 H.2.1.val (Nat.lt_succ_iff.mp H.2.1.isLt)
    have hle3 := h1 H'.1.val (Nat.lt_succ_iff.mp H'.1.isLt)
    have hle4 := h1 H'.2.1.val (Nat.lt_succ_iff.mp H'.2.1.isLt)
    have hu := le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_left (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
    omega
  have hsym_diff : ∀ (A B : Finset (Fin (n - D))), (∀ s ∉ bad, s ∈ A ↔ s ∈ B) →
      |(A.card : ℝ) - (B.card : ℝ)| ≤ (bad.card : ℝ) := by
    intro A B hAB
    have h1 : A \ B ⊆ bad := fun s hs => by
      by_contra hnb; have h := hAB s hnb; simp only [Finset.mem_sdiff] at hs; exact hs.2 (h.mp hs.1)
    have h2 : B \ A ⊆ bad := fun s hs => by
      by_contra hnb; have h := hAB s hnb; simp only [Finset.mem_sdiff] at hs; exact hs.2 (h.mpr hs.1)
    have hc1 : A.card ≤ B.card + bad.card := by
      have : A ⊆ B ∪ bad := fun s hs => by
        by_cases hb : s ∈ B; exact Finset.mem_union_left _ hb
        exact Finset.mem_union_right _ (h1 (Finset.mem_sdiff.mpr ⟨hs, hb⟩))
      exact le_trans (Finset.card_le_card this) (Finset.card_union_le _ _)
    have hc2 : B.card ≤ A.card + bad.card := by
      have : B ⊆ A ∪ bad := fun s hs => by
        by_cases ha : s ∈ A; exact Finset.mem_union_left _ ha
        exact Finset.mem_union_right _ (h2 (Finset.mem_sdiff.mpr ⟨hs, ha⟩))
      exact le_trans (Finset.card_le_card this) (Finset.card_union_le _ _)
    have hc1R : (A.card : ℝ) ≤ (B.card : ℝ) + (bad.card : ℝ) := by exact_mod_cast hc1
    have hc2R : (B.card : ℝ) ≤ (A.card : ℝ) + (bad.card : ℝ) := by exact_mod_cast hc2
    rw [abs_le]; constructor <;> linarith
  have hagree : ∀ s ∉ bad,
      (isDistinguishingAt ω H H' (D + s.val) (Nat.le_add_right D s.val) (by omega)) ↔
      (isDistinguishingAt ω' H H' (D + s.val) (Nat.le_add_right D s.val) (by omega)) := by
    intro s hs
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hs
    rcases hs with ⟨h1, h2, h3, h4⟩
    have heq1 : ω ⟨D + s.val - H.1.val, by omega⟩ = ω' ⟨D + s.val - H.1.val, by omega⟩ :=
      heq _ (fun h => h1 (congrArg Fin.val h))
    have heq2 : ω ⟨D + s.val - H.2.1.val, by omega⟩ = ω' ⟨D + s.val - H.2.1.val, by omega⟩ :=
      heq _ (fun h => h2 (congrArg Fin.val h))
    have heq3 : ω ⟨D + s.val - H'.1.val, by omega⟩ = ω' ⟨D + s.val - H'.1.val, by omega⟩ :=
      heq _ (fun h => h3 (congrArg Fin.val h))
    have heq4 : ω ⟨D + s.val - H'.2.1.val, by omega⟩ = ω' ⟨D + s.val - H'.2.1.val, by omega⟩ :=
      heq _ (fun h => h4 (congrArg Fin.val h))
    unfold isDistinguishingAt isMarkedAt; dsimp only
    rw [heq1, heq2, heq3, heq4]
  have h := hsym_diff
    (Finset.univ.filter (fun s : Fin (n - D) => isDistinguishingAt ω H H' (D + s.val) (Nat.le_add_right D s.val) (by omega)))
    (Finset.univ.filter (fun s : Fin (n - D) => isDistinguishingAt ω' H H' (D + s.val) (Nat.le_add_right D s.val) (by omega)))
    (fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hagree s hs)
  have h4 : (bad.card : ℝ) ≤ 4 := by exact_mod_cast hbad_le
  exact le_trans h h4

/-- Mask size of user 1 (resp. user 2) in a pilot draw `ω`. -/
def maskSize1 {n C : ℕ} (ω : Fin n → PhasePilotDraw C) : ℕ :=
  (Finset.univ.filter (fun p : Fin n => (ω p).1.1 = true)).card

def maskSize2 {n C : ℕ} (ω : Fin n → PhasePilotDraw C) : ℕ :=
  (Finset.univ.filter (fun p : Fin n => (ω p).2.1 = true)).card

lemma maskSize1_bounded_diff {n C : ℕ} (p : Fin n) (ω ω' : Fin n → PhasePilotDraw C)
    (heq : ∀ q ≠ p, ω q = ω' q) :
    |((maskSize1 ω : ℕ) : ℝ) - ((maskSize1 ω' : ℕ) : ℝ)| ≤ 1 := by
  have hc1 : maskSize1 ω ≤ maskSize1 ω' + 1 := by
    unfold maskSize1
    have hsub : Finset.univ.filter (fun q : Fin n => (ω q).1.1 = true) ⊆
        insert p (Finset.univ.filter (fun q : Fin n => (ω' q).1.1 = true)) := by
      intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hq ⊢
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right; rw [← heq q hqp]; exact hq
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hc2 : maskSize1 ω' ≤ maskSize1 ω + 1 := by
    unfold maskSize1
    have hsub : Finset.univ.filter (fun q : Fin n => (ω' q).1.1 = true) ⊆
        insert p (Finset.univ.filter (fun q : Fin n => (ω q).1.1 = true)) := by
      intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hq ⊢
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right; rw [heq q hqp]; exact hq
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hc1R : (maskSize1 ω : ℝ) ≤ (maskSize1 ω' : ℝ) + 1 := by exact_mod_cast hc1
  have hc2R : (maskSize1 ω' : ℝ) ≤ (maskSize1 ω : ℝ) + 1 := by exact_mod_cast hc2
  rw [abs_le]; constructor <;> linarith

lemma maskSize2_bounded_diff {n C : ℕ} (p : Fin n) (ω ω' : Fin n → PhasePilotDraw C)
    (heq : ∀ q ≠ p, ω q = ω' q) :
    |((maskSize2 ω : ℕ) : ℝ) - ((maskSize2 ω' : ℕ) : ℝ)| ≤ 1 := by
  have hc1 : maskSize2 ω ≤ maskSize2 ω' + 1 := by
    unfold maskSize2
    have hsub : Finset.univ.filter (fun q : Fin n => (ω q).2.1 = true) ⊆
        insert p (Finset.univ.filter (fun q : Fin n => (ω' q).2.1 = true)) := by
      intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hq ⊢
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right; rw [← heq q hqp]; exact hq
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hc2 : maskSize2 ω' ≤ maskSize2 ω + 1 := by
    unfold maskSize2
    have hsub : Finset.univ.filter (fun q : Fin n => (ω' q).2.1 = true) ⊆
        insert p (Finset.univ.filter (fun q : Fin n => (ω q).2.1 = true)) := by
      intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hq ⊢
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right; rw [heq q hqp]; exact hq
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hc1R : (maskSize2 ω : ℝ) ≤ (maskSize2 ω' : ℝ) + 1 := by exact_mod_cast hc1
  have hc2R : (maskSize2 ω' : ℝ) ≤ (maskSize2 ω : ℝ) + 1 := by exact_mod_cast hc2
  rw [abs_le]; constructor <;> linarith

/-! ### Expectation Lower Bound for `distPilotCount` and `maskSize` -/

/-- Under `piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0 hρ1)`, `E[maskSize1] = ρ * n`. -/
lemma expect_maskSize1 {n C : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    distExpect (piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0 hρ1))
      (fun ω => (maskSize1 ω : ℝ)) = ρ * (n : ℝ) := by
  -- Linearity of expectation over `p : Fin n`: `E[1_{(ω p).1.1 = true}] = ρ`!
  have hrew : ∀ ω : Fin n → PhasePilotDraw C,
      (maskSize1 ω : ℝ) = ∑ p : Fin n, if (ω p).1.1 = true then (1 : ℝ) else 0 := fun ω => by
    unfold maskSize1; rw [Finset.sum_boole]
  unfold distExpect; simp_rw [hrew, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ p : Fin n,
      ∑ ω : Fin n → PhasePilotDraw C, (piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0 hρ1)).pmf ω *
        (if (ω p).1.1 = true then (1 : ℝ) else 0) = ρ := by
    intro p
    -- Factor out coordinate `p` from the product sum!
    let P := phasePilotDist C ρ hρ0 hρ1
    have hsplit : ∑ ω : Fin n → PhasePilotDraw C,
        (∏ q : Fin n, P.pmf (ω q)) * (if (ω p).1.1 = true then (1 : ℝ) else 0) =
        (∑ x : PhasePilotDraw C, P.pmf x * (if x.1.1 = true then (1 : ℝ) else 0)) *
        (∏ q ∈ Finset.univ.erase p, ∑ _x : PhasePilotDraw C, P.pmf _x) := by
      have hterm : ∀ ω : Fin n → PhasePilotDraw C,
          (∏ q : Fin n, P.pmf (ω q)) * (if (ω p).1.1 = true then (1 : ℝ) else 0) =
          ∏ q : Fin n, (P.pmf (ω q) * (if q = p then (if (ω q).1.1 = true then (1 : ℝ) else 0) else 1)) := fun ω => by
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun q x => P.pmf x * (if q = p then (if x.1.1 = true then (1 : ℝ) else 0) else 1))]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => by simp
      · refine Finset.prod_congr rfl fun q hq => ?_
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        refine Finset.sum_congr rfl fun x _ => by simp [hqp]
    change ∑ ω : Fin n → PhasePilotDraw C,
        (∏ q : Fin n, P.pmf (ω q)) * (if (ω p).1.1 = true then (1 : ℝ) else 0) = ρ
    rw [hsplit]
    have hone : ∏ _q ∈ Finset.univ.erase p, ∑ x : PhasePilotDraw C, P.pmf x = 1 :=
      Finset.prod_eq_one fun _ _ => P.sum_one
    rw [hone, mul_one]
    -- Compute `∑ x : PhasePilotDraw C, P.pmf x * (if x.1.1 = true then 1 else 0) = ρ`!
    dsimp only [P, phasePilotDist, ProbDist.prod]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (b1 : Bool) (s1 : Fin C → Fin 3),
        (∑ b2 : Bool, ∑ s2 : Fin C → Fin 3,
          (ProbDist.bernoulli ρ hρ0 hρ1).pmf b1 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s1 *
            ((ProbDist.bernoulli ρ hρ0 hρ1).pmf b2 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s2) *
            (if b1 = true then (1 : ℝ) else 0)) =
        (ProbDist.bernoulli ρ hρ0 hρ1).pmf b1 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s1 *
          (if b1 = true then (1 : ℝ) else 0) := fun b1 s1 => by
      have hpull : ∀ b2 s2,
          (ProbDist.bernoulli ρ hρ0 hρ1).pmf b1 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s1 *
            ((ProbDist.bernoulli ρ hρ0 hρ1).pmf b2 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s2) *
            (if b1 = true then (1 : ℝ) else 0) =
          ((ProbDist.bernoulli ρ hρ0 hρ1).pmf b1 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s1 *
            (if b1 = true then (1 : ℝ) else 0)) *
            ((ProbDist.bernoulli ρ hρ0 hρ1).pmf b2 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s2) := fun _ _ => by ring
      simp_rw [hpull, ← Finset.mul_sum]
      have hs2 : ∑ b2 : Bool, (ProbDist.bernoulli ρ hρ0 hρ1).pmf b2 *
          ∑ s2 : Fin C → Fin 3, (ProbDist.uniform (α := Fin C → Fin 3)).pmf s2 = 1 := by
        simp_rw [(ProbDist.uniform (α := Fin C → Fin 3)).sum_one, mul_one]; exact (ProbDist.bernoulli ρ hρ0 hρ1).sum_one
      rw [hs2, mul_one]
    simp_rw [hinner]
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add, mul_one]
    rw [← Finset.mul_sum, (ProbDist.uniform (α := Fin C → Fin 3)).sum_one, mul_one]
    simp [ProbDist.bernoulli]
  simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]

/-- Under `piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0 hρ1)`, `E[maskSize2] = ρ * n`. -/
lemma expect_maskSize2 {n C : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    distExpect (piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0 hρ1))
      (fun ω => (maskSize2 ω : ℝ)) = ρ * (n : ℝ) := by
  have hrew : ∀ ω : Fin n → PhasePilotDraw C,
      (maskSize2 ω : ℝ) = ∑ p : Fin n, if (ω p).2.1 = true then (1 : ℝ) else 0 := fun ω => by
    unfold maskSize2; rw [Finset.sum_boole]
  unfold distExpect; simp_rw [hrew, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ p : Fin n,
      ∑ ω : Fin n → PhasePilotDraw C, (piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0 hρ1)).pmf ω *
        (if (ω p).2.1 = true then (1 : ℝ) else 0) = ρ := by
    intro p
    let P := phasePilotDist C ρ hρ0 hρ1
    have hsplit : ∑ ω : Fin n → PhasePilotDraw C,
        (∏ q : Fin n, P.pmf (ω q)) * (if (ω p).2.1 = true then (1 : ℝ) else 0) =
        (∑ x : PhasePilotDraw C, P.pmf x * (if x.2.1 = true then (1 : ℝ) else 0)) *
        (∏ q ∈ Finset.univ.erase p, ∑ _x : PhasePilotDraw C, P.pmf _x) := by
      have hterm : ∀ ω : Fin n → PhasePilotDraw C,
          (∏ q : Fin n, P.pmf (ω q)) * (if (ω p).2.1 = true then (1 : ℝ) else 0) =
          ∏ q : Fin n, (P.pmf (ω q) * (if q = p then (if (ω q).2.1 = true then (1 : ℝ) else 0) else 1)) := fun ω => by
        rw [Finset.prod_mul_distrib]; congr 1
        rw [Finset.prod_eq_single p]; · simp
        · intro q _ hqp; simp [hqp]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun q x => P.pmf x * (if q = p then (if x.2.1 = true then (1 : ℝ) else 0) else 1)),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => by simp
      · refine Finset.prod_congr rfl fun q hq => by
          have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
          refine Finset.sum_congr rfl fun x _ => by simp [hqp]
    change ∑ ω : Fin n → PhasePilotDraw C,
        (∏ q : Fin n, P.pmf (ω q)) * (if (ω p).2.1 = true then (1 : ℝ) else 0) = ρ
    rw [hsplit]
    have hone : ∏ _q ∈ Finset.univ.erase p, ∑ x : PhasePilotDraw C, P.pmf x = 1 :=
      Finset.prod_eq_one fun _ _ => P.sum_one
    rw [hone, mul_one]
    dsimp only [P, phasePilotDist, ProbDist.prod]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (b1 : Bool) (s1 : Fin C → Fin 3),
        (∑ b2 : Bool, ∑ s2 : Fin C → Fin 3,
          (ProbDist.bernoulli ρ hρ0 hρ1).pmf b1 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s1 *
            ((ProbDist.bernoulli ρ hρ0 hρ1).pmf b2 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s2) *
            (if b2 = true then (1 : ℝ) else 0)) =
        (ProbDist.bernoulli ρ hρ0 hρ1).pmf b1 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s1 * ρ := fun b1 s1 => by
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_one]
      have hpull : ∀ s2,
          (ProbDist.bernoulli ρ hρ0 hρ1).pmf b1 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s1 *
            ((ProbDist.bernoulli ρ hρ0 hρ1).pmf true * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s2) =
          ((ProbDist.bernoulli ρ hρ0 hρ1).pmf b1 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s1 * ρ) *
            (ProbDist.uniform (α := Fin C → Fin 3)).pmf s2 := fun _ => by simp [ProbDist.bernoulli]; ring
      simp_rw [hpull, ← Finset.mul_sum, (ProbDist.uniform (α := Fin C → Fin 3)).sum_one, mul_one]
    simp_rw [hinner, ← Finset.sum_mul]
    have h1 : ∑ b1 : Bool, ∑ s1 : Fin C → Fin 3,
        (ProbDist.bernoulli ρ hρ0 hρ1).pmf b1 * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s1 = 1 := by
      simp_rw [← Finset.mul_sum, (ProbDist.uniform (α := Fin C → Fin 3)).sum_one, mul_one]
      exact (ProbDist.bernoulli ρ hρ0 hρ1).sum_one
    rw [h1, one_mul]
  simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]

/-- Helper: under uniform `Fin C → Fin 3`, the probability of fixing 1 coordinate to `v` is `1/3`,
    and of fixing 2 distinct coordinates `c₁ ≠ c₂` to `(v₁, v₂)` is `1/9`. -/
lemma uniform_fin3_prob_one {C : ℕ} (c : Fin C) (v : Fin 3) :
    (∑ s : Fin C → Fin 3, if s c = v then (ProbDist.uniform (α := Fin C → Fin 3)).pmf s else 0) = 1 / 3 := by
  have hcard : (Finset.univ.filter (fun s : Fin C → Fin 3 => s c = v)).card * 3 = Fintype.card (Fin C → Fin 3) := by
    let e : (Fin C → Fin 3) ≃ Fin 3 × ({x : Fin C // x ≠ c} → Fin 3) :=
      { toFun := fun s => (s c, fun x => s x.val)
        invFun := fun p x => if h : x = c then p.1 else p.2 ⟨x, h⟩
        left_inv := fun s => by funext x; by_cases h : x = c <;> simp [h]
        right_inv := fun ⟨a, g⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨x, hx⟩; simp [hx] }
    have hfilt : (Finset.univ.filter (fun s : Fin C → Fin 3 => s c = v)).card =
        Fintype.card ({x : Fin C // x ≠ c} → Fin 3) := by
      let f : ({x : Fin C // x ≠ c} → Fin 3) → (Fin C → Fin 3) := fun g x => if h : x = c then v else g ⟨x, h⟩
      have himg : Finset.univ.filter (fun s : Fin C → Fin 3 => s c = v) = Finset.univ.image f := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hs; refine ⟨fun x => s x.val, ?_⟩; funext x; by_cases h : x = c <;> simp [h, hs]
        · rintro ⟨g, rfl⟩; simp
      rw [himg, Finset.card_image_of_injective _ (fun g₁ g₂ heq => by
        funext ⟨x, hx⟩; have := congrFun heq x; simp [f, hx] at this; exact this), Finset.card_univ]
    rw [hfilt, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hsum : (∑ s : Fin C → Fin 3, if s c = v then (ProbDist.uniform (α := Fin C → Fin 3)).pmf s else 0) =
      ((Finset.univ.filter (fun s : Fin C → Fin 3 => s c = v)).card : ℝ) / (Fintype.card (Fin C → Fin 3) : ℝ) := by
    rw [← Finset.sum_filter]; simp [ProbDist.uniform, div_eq_mul_inv]
  rw [hsum]
  have hcardR : ((Finset.univ.filter (fun s : Fin C → Fin 3 => s c = v)).card : ℝ) * 3 =
      (Fintype.card (Fin C → Fin 3) : ℝ) := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < (Fintype.card (Fin C → Fin 3) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← hcardR]; field_simp [show ((Finset.univ.filter (fun s : Fin C → Fin 3 => s c = v)).card : ℝ) ≠ 0 by
    intro h0; rw [h0, zero_mul] at hcardR; linarith]

lemma uniform_fin3_prob_two {C : ℕ} {c₁ c₂ : Fin C} (hne : c₁ ≠ c₂) (v₁ v₂ : Fin 3) :
    (∑ s : Fin C → Fin 3, if s c₁ = v₁ ∧ s c₂ = v₂ then (ProbDist.uniform (α := Fin C → Fin 3)).pmf s else 0) = 1 / 9 := by
  have hcard : (Finset.univ.filter (fun s : Fin C → Fin 3 => s c₁ = v₁ ∧ s c₂ = v₂)).card * 9 =
      Fintype.card (Fin C → Fin 3) := by
    let e : (Fin C → Fin 3) ≃ (Fin 3 × Fin 3) × ({x : Fin C // x ≠ c₁ ∧ x ≠ c₂} → Fin 3) :=
      { toFun := fun s => ((s c₁, s c₂), fun x => s x.val)
        invFun := fun p x => if h1 : x = c₁ then p.1.1 else if h2 : x = c₂ then p.1.2 else p.2 ⟨x, h1, h2⟩
        left_inv := fun s => by
          funext x
          by_cases h1 : x = c₁
          · simp [h1]
          · by_cases h2 : x = c₂
            · subst h2; simp [h1]
            · simp [h1, h2]
        right_inv := fun ⟨⟨a, b⟩, g⟩ => by
          apply Prod.ext
          · apply Prod.ext <;> simp [hne.symm]
          · funext ⟨x, hx1, hx2⟩; simp [hx1, hx2] }
    have hfilt : (Finset.univ.filter (fun s : Fin C → Fin 3 => s c₁ = v₁ ∧ s c₂ = v₂)).card =
        Fintype.card ({x : Fin C // x ≠ c₁ ∧ x ≠ c₂} → Fin 3) := by
      let f : ({x : Fin C // x ≠ c₁ ∧ x ≠ c₂} → Fin 3) → (Fin C → Fin 3) :=
        fun g x => if h1 : x = c₁ then v₁ else if h2 : x = c₂ then v₂ else g ⟨x, h1, h2⟩
      have himg : Finset.univ.filter (fun s : Fin C → Fin 3 => s c₁ = v₁ ∧ s c₂ = v₂) = Finset.univ.image f := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro ⟨h1, h2⟩; refine ⟨fun x => s x.val, ?_⟩
          funext x
          by_cases hx1 : x = c₁
          · simp [hx1, h1]
          · by_cases hx2 : x = c₂
            · subst hx2; simp [hx1, h2]
            · simp [hx1, hx2]
        · rintro ⟨g, rfl⟩; simp [hne.symm]
      rw [himg, Finset.card_image_of_injective _ (fun g₁ g₂ heq => by
        funext ⟨x, hx1, hx2⟩; have := congrFun heq x; simp [f, hx1, hx2] at this; exact this), Finset.card_univ]
    rw [hfilt, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring
  have hsum : (∑ s : Fin C → Fin 3, if s c₁ = v₁ ∧ s c₂ = v₂ then (ProbDist.uniform (α := Fin C → Fin 3)).pmf s else 0) =
      ((Finset.univ.filter (fun s : Fin C → Fin 3 => s c₁ = v₁ ∧ s c₂ = v₂)).card : ℝ) / (Fintype.card (Fin C → Fin 3) : ℝ) := by
    rw [← Finset.sum_filter]; simp [ProbDist.uniform, div_eq_mul_inv]
  rw [hsum]
  have hcardR : ((Finset.univ.filter (fun s : Fin C → Fin 3 => s c₁ = v₁ ∧ s c₂ = v₂)).card : ℝ) * 9 =
      (Fintype.card (Fin C → Fin 3) : ℝ) := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < (Fintype.card (Fin C → Fin 3) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← hcardR]; field_simp [show ((Finset.univ.filter (fun s : Fin C → Fin 3 => s c₁ = v₁ ∧ s c₂ = v₂)).card : ℝ) ≠ 0 by
    intro h0; rw [h0, zero_mul] at hcardR; linarith]

/-- Single-user probability lower bound: for any `p, p' : Fin n`, `χ, χ' : Fin C`, `v, v' : Fin 3`
    with `(p = p' ∧ χ = χ') → v = v'`, the probability under i.i.d. `(Bern(ρ) × Unif(Fin C → Fin 3))`
    that both `p, p'` are marked and emit `v, v'` at colors `χ, χ'` is at least `ρ² / 9`. -/
lemma single_user_pilot_prob_ge {n C : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (p p' : Fin n) (χ χ' : Fin C) (v v' : Fin 3) (hcompat : p = p' → χ = χ' → v = v') :
    let Q := (ProbDist.bernoulli ρ hρ0 hρ1).prod (ProbDist.uniform (α := Fin C → Fin 3))
    ρ ^ 2 / 9 ≤ ∑ u : Fin n → Bool × (Fin C → Fin 3),
      if (u p).1 = true ∧ (u p').1 = true ∧ (u p).2 χ = v ∧ (u p').2 χ' = v' then
        (piProdDist (fun _ : Fin n => Q)).pmf u else 0 := by
  intro Q
  -- Helper: single-phase event probability for one fixed `(χ, v)` is `ρ / 3`
  have h1 : ∀ (c : Fin C) (val : Fin 3),
      (∑ x : Bool × (Fin C → Fin 3), if x.1 = true ∧ x.2 c = val then Q.pmf x else 0) = ρ / 3 := fun c val => by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero, zero_add, true_and]
    dsimp only [Q, ProbDist.prod]
    have hpull : ∀ s : Fin C → Fin 3,
        (if s c = val then (ProbDist.bernoulli ρ hρ0 hρ1).pmf true * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s else 0) =
        ρ * (if s c = val then (ProbDist.uniform (α := Fin C → Fin 3)).pmf s else 0) := fun s => by
      split_ifs <;> simp [ProbDist.bernoulli]
    simp_rw [hpull, ← Finset.mul_sum, uniform_fin3_prob_one c val]; ring
  have h2 : ∀ {c₁ c₂ : Fin C}, c₁ ≠ c₂ → ∀ (val₁ val₂ : Fin 3),
      (∑ x : Bool × (Fin C → Fin 3), if x.1 = true ∧ x.2 c₁ = val₁ ∧ x.2 c₂ = val₂ then Q.pmf x else 0) = ρ / 9 :=
    fun {c₁ c₂} hne val₁ val₂ => by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero, zero_add, true_and]
      dsimp only [Q, ProbDist.prod]
      have hpull : ∀ s : Fin C → Fin 3,
          (if s c₁ = val₁ ∧ s c₂ = val₂ then (ProbDist.bernoulli ρ hρ0 hρ1).pmf true * (ProbDist.uniform (α := Fin C → Fin 3)).pmf s else 0) =
          ρ * (if s c₁ = val₁ ∧ s c₂ = val₂ then (ProbDist.uniform (α := Fin C → Fin 3)).pmf s else 0) := fun s => by
        split_ifs <;> simp [ProbDist.bernoulli]
      simp_rw [hpull, ← Finset.mul_sum, uniform_fin3_prob_two hne val₁ val₂]; ring
  by_cases hpp : p = p'
  · subst hpp
    -- Single coordinate `p`! Factor out `p` from `piProdDist`:
    have hfactor : ∀ (E : Bool × (Fin C → Fin 3) → Prop) [DecidablePred E],
        (∑ u : Fin n → Bool × (Fin C → Fin 3), if E (u p) then (piProdDist (fun _ : Fin n => Q)).pmf u else 0) =
        ∑ x : Bool × (Fin C → Fin 3), if E x then Q.pmf x else 0 := by
      intro E _
      have hterm : ∀ u : Fin n → Bool × (Fin C → Fin 3),
          (if E (u p) then (piProdDist (fun _ : Fin n => Q)).pmf u else 0) =
          ∏ q : Fin n, (if q = p then (if E (u q) then Q.pmf (u q) else 0) else Q.pmf (u q)) := fun u => by
        unfold piProdDist; dsimp only
        by_cases hE : E (u p)
        · rw [if_pos hE]
          refine Finset.prod_congr rfl fun q _ => ?_
          by_cases hqp : q = p
          · subst hqp; simp [hE]
          · simp [hqp]
        · rw [if_neg hE]
          symm; exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hE])
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun q x => if q = p then (if E x then Q.pmf x else 0) else Q.pmf x),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      have hone : ∏ q ∈ Finset.univ.erase p, ∑ x : Bool × (Fin C → Fin 3), (if q = p then (if E x then Q.pmf x else 0) else Q.pmf x) = 1 :=
        Finset.prod_eq_one fun q hq => by
          have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
          simp [hqp, Q.sum_one]
      rw [hone, mul_one]; simp
    by_cases hχ : χ = χ'
    · subst hχ
      have hv : v = v' := hcompat rfl rfl
      subst hv
      have heq : (∑ u : Fin n → Bool × (Fin C → Fin 3),
          if (u p).1 = true ∧ (u p).1 = true ∧ (u p).2 χ = v ∧ (u p).2 χ = v then
            (piProdDist (fun _ : Fin n => Q)).pmf u else 0) =
          ∑ u : Fin n → Bool × (Fin C → Fin 3),
            if (u p).1 = true ∧ (u p).2 χ = v then (piProdDist (fun _ : Fin n => Q)).pmf u else 0 :=
        Finset.sum_congr rfl fun u _ => by simp [and_self]
      rw [heq, hfactor (fun x => x.1 = true ∧ x.2 χ = v), h1 χ v]
      nlinarith
    · have heq : (∑ u : Fin n → Bool × (Fin C → Fin 3),
          if (u p).1 = true ∧ (u p).1 = true ∧ (u p).2 χ = v ∧ (u p).2 χ' = v' then
            (piProdDist (fun _ : Fin n => Q)).pmf u else 0) =
          ∑ u : Fin n → Bool × (Fin C → Fin 3),
            if (u p).1 = true ∧ (u p).2 χ = v ∧ (u p).2 χ' = v' then (piProdDist (fun _ : Fin n => Q)).pmf u else 0 :=
        Finset.sum_congr rfl fun u _ => by simp [and_self]
      rw [heq, hfactor (fun x => x.1 = true ∧ x.2 χ = v ∧ x.2 χ' = v'), h2 hχ v v']
      nlinarith
  · -- Distinct coordinates `p ≠ p'`! Factor out both `p` and `p'` from `piProdDist`:
    have hterm : ∀ u : Fin n → Bool × (Fin C → Fin 3),
        (if (u p).1 = true ∧ (u p').1 = true ∧ (u p).2 χ = v ∧ (u p').2 χ' = v' then
          (piProdDist (fun _ : Fin n => Q)).pmf u else 0) =
        ∏ q : Fin n,
          (if q = p then (if (u q).1 = true ∧ (u q).2 χ = v then Q.pmf (u q) else 0)
           else if q = p' then (if (u q).1 = true ∧ (u q).2 χ' = v' then Q.pmf (u q) else 0)
           else Q.pmf (u q)) := fun u => by
      unfold piProdDist; dsimp only
      by_cases hE : (u p).1 = true ∧ (u p').1 = true ∧ (u p).2 χ = v ∧ (u p').2 χ' = v'
      · rw [if_pos hE]
        refine Finset.prod_congr rfl fun q _ => ?_
        by_cases hqp : q = p
        · subst hqp; simp [hE.1, hE.2.2.1]
        · by_cases hqp' : q = p'
          · subst hqp'; simp [hqp, hE.2.1, hE.2.2.2]
          · simp [hqp, hqp']
      · rw [if_neg hE]; symm
        by_cases h1' : (u p).1 = true ∧ (u p).2 χ = v
        · have h2' : ¬ ((u p').1 = true ∧ (u p').2 χ' = v') := fun h2' => hE ⟨h1'.1, h2'.1, h1'.2, h2'.2⟩
          exact Finset.prod_eq_zero (Finset.mem_univ p') (by simp [Ne.symm hpp, h2'])
        · exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [h1'])
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun q x => if q = p then (if x.1 = true ∧ x.2 χ = v then Q.pmf x else 0)
      else if q = p' then (if x.1 = true ∧ x.2 χ' = v' then Q.pmf x else 0) else Q.pmf x),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    have hp'_mem : p' ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpp, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase p) _ hp'_mem]
    have hone : ∏ q ∈ (Finset.univ.erase p).erase p', ∑ x : Bool × (Fin C → Fin 3),
        (if q = p then (if x.1 = true ∧ x.2 χ = v then Q.pmf x else 0)
         else if q = p' then (if x.1 = true ∧ x.2 χ' = v' then Q.pmf x else 0)
         else Q.pmf x) = 1 :=
      Finset.prod_eq_one fun q hq => by
        have hqp' : q ≠ p' := (Finset.mem_erase.mp hq).1
        have hqp : q ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        simp [hqp, hqp', Q.sum_one]
    rw [hone, mul_one]
    have hp_val : (∑ x : Bool × (Fin C → Fin 3),
        if p = p then (if x.1 = true ∧ x.2 χ = v then Q.pmf x else 0)
        else if p = p' then (if x.1 = true ∧ x.2 χ' = v' then Q.pmf x else 0) else Q.pmf x) = ρ / 3 := by
      simpa using h1 χ v
    have hp'_val : (∑ x : Bool × (Fin C → Fin 3),
        if p' = p then (if x.1 = true ∧ x.2 χ = v then Q.pmf x else 0)
        else if p' = p' then (if x.1 = true ∧ x.2 χ' = v' then Q.pmf x else 0) else Q.pmf x) = ρ / 3 := by
      simpa [Ne.symm hpp] using h1 χ' v'
    rw [hp_val, hp'_val]; ring_nf; exact le_rfl

/-- Expectation lower bound for `distPilotCount`: for any distinct hypotheses `H ≠ H'`,
    `E[distPilotCount hDn ω H H'] ≥ (ρ⁴ / 81) * (n - D)`. -/
theorem expect_distPilotCount_ge {n D C : ℕ} (hDn : D ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {H H' : PilotHyp D C} (hne : H ≠ H') :
    (ρ ^ 4 / 81) * ((n - D : ℕ) : ℝ) ≤
      distExpect (piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0 hρ1))
        (fun ω => (distPilotCount hDn ω H H' : ℝ)) := by
  have hrew : ∀ ω : Fin n → PhasePilotDraw C,
      (distPilotCount hDn ω H H' : ℝ) = ∑ s : Fin (n - D),
        if isDistinguishingAt ω H H' (D + s.val) (Nat.le_add_right D s.val) (by omega) then (1 : ℝ) else 0 := fun ω => by
    unfold distPilotCount; rw [Finset.sum_boole]
  unfold distExpect; simp_rw [hrew, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ s : Fin (n - D),
      ρ ^ 4 / 81 ≤ ∑ ω : Fin n → PhasePilotDraw C,
        (piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0 hρ1)).pmf ω *
          (if isDistinguishingAt ω H H' (D + s.val) (Nat.le_add_right D s.val) (by omega) then (1 : ℝ) else 0) := by
    intro s
    -- Split `ω : Fin n → (A × B)` into `(u₁ : Fin n → A, u₂ : Fin n → B)`!
    let Q := (ProbDist.bernoulli ρ hρ0 hρ1).prod (ProbDist.uniform (α := Fin C → Fin 3))
    let e : (Fin n → PhasePilotDraw C) ≃ (Fin n → Bool × (Fin C → Fin 3)) × (Fin n → Bool × (Fin C → Fin 3)) :=
      { toFun := fun ω => (fun q => (ω q).1, fun q => (ω q).2)
        invFun := fun p q => (p.1 q, p.2 q)
        left_inv := fun _ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
    have hpmf : ∀ ω : Fin n → PhasePilotDraw C,
        (piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0 hρ1)).pmf ω =
        (piProdDist (fun _ : Fin n => Q)).pmf (e ω).1 * (piProdDist (fun _ : Fin n => Q)).pmf (e ω).2 := fun ω => by
      change ∏ q : Fin n, (Q.pmf (ω q).1 * Q.pmf (ω q).2) =
        (∏ q : Fin n, Q.pmf (ω q).1) * (∏ q : Fin n, Q.pmf (ω q).2)
      exact Finset.prod_mul_distrib
    let p₁ : Fin n := ⟨D + s.val - H.1.val, by omega⟩
    let p₂ : Fin n := ⟨D + s.val - H.2.1.val, by omega⟩
    let p₁' : Fin n := ⟨D + s.val - H'.1.val, by omega⟩
    let p₂' : Fin n := ⟨D + s.val - H'.2.1.val, by omega⟩
    by_cases h1 : (H.1, H.2.2.1) ≠ (H'.1, H'.2.2.1)
    · have hcompat1 : p₁ = p₁' → H.2.2.1 = H'.2.2.1 → (0 : Fin 3) = 1 := fun hp hχ => by
        exfalso; apply h1; apply Prod.ext
        · apply Fin.ext; dsimp only; have hpv := congrArg Fin.val hp; dsimp only [p₁, p₁'] at hpv
          have hlt1 := H.1.isLt; have hlt2 := H'.1.isLt; omega
        · exact hχ
      have hprob1 := single_user_pilot_prob_ge hρ0 hρ1 p₁ p₁' H.2.2.1 H'.2.2.1 0 1 hcompat1
      have hprob2 := single_user_pilot_prob_ge hρ0 hρ1 p₂ p₂' H.2.2.2 H'.2.2.2 0 0 (fun _ _ => rfl)
      have hsum_eq : ∑ ω : Fin n → PhasePilotDraw C,
          (piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0 hρ1)).pmf ω *
            (if isDistinguishingAt ω H H' (D + s.val) (Nat.le_add_right D s.val) (by omega) then (1 : ℝ) else 0) =
          (∑ u₁ : Fin n → Bool × (Fin C → Fin 3),
            if (u₁ p₁).1 = true ∧ (u₁ p₁').1 = true ∧ (u₁ p₁).2 H.2.2.1 = 0 ∧ (u₁ p₁').2 H'.2.2.1 = 1 then
              (piProdDist (fun _ : Fin n => Q)).pmf u₁ else 0) *
          (∑ u₂ : Fin n → Bool × (Fin C → Fin 3),
            if (u₂ p₂).1 = true ∧ (u₂ p₂').1 = true ∧ (u₂ p₂).2 H.2.2.2 = 0 ∧ (u₂ p₂').2 H'.2.2.2 = 0 then
              (piProdDist (fun _ : Fin n => Q)).pmf u₂ else 0) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ fun ω => ?_
        rw [hpmf ω]; dsimp only [e]
        have hiff : isDistinguishingAt ω H H' (D + s.val) (Nat.le_add_right D s.val) (by omega) ↔
            ((ω p₁).1.1 = true ∧ (ω p₁').1.1 = true ∧ (ω p₁).1.2 H.2.2.1 = 0 ∧ (ω p₁').1.2 H'.2.2.1 = 1) ∧
            ((ω p₂).2.1 = true ∧ (ω p₂').2.1 = true ∧ (ω p₂).2.2 H.2.2.2 = 0 ∧ (ω p₂').2.2 H'.2.2.2 = 0) := by
          unfold isDistinguishingAt isMarkedAt; dsimp only [p₁, p₂, p₁', p₂']; rw [if_pos h1]; tauto
        by_cases ha : (ω p₁).1.1 = true ∧ (ω p₁').1.1 = true ∧ (ω p₁).1.2 H.2.2.1 = 0 ∧ (ω p₁').1.2 H'.2.2.1 = 1 <;>
        by_cases hb : (ω p₂).2.1 = true ∧ (ω p₂').2.1 = true ∧ (ω p₂).2.2 H.2.2.2 = 0 ∧ (ω p₂').2.2 H'.2.2.2 = 0 <;>
        simp [hiff, ha, hb]
      rw [hsum_eq]
      have hnn1 : 0 ≤ ρ ^ 2 / 9 := by positivity
      calc ρ ^ 4 / 81 = (ρ ^ 2 / 9) * (ρ ^ 2 / 9) := by ring
        _ ≤ _ := mul_le_mul hprob1 hprob2 hnn1 (le_trans hnn1 hprob1)
    · push_neg at h1
      have h2 : (H.2.1, H.2.2.2) ≠ (H'.2.1, H'.2.2.2) := by
        intro h2; apply hne
        rcases H with ⟨d1, d2, c1, c2⟩; rcases H' with ⟨d1', d2', c1', c2'⟩
        simp only [Prod.mk.injEq] at h1 h2 ⊢; exact ⟨h1.1, h2.1, h1.2, h2.2⟩
      have hcompat2 : p₂ = p₂' → H.2.2.2 = H'.2.2.2 → (1 : Fin 3) = 2 := fun hp hχ => by
        exfalso; apply h2; apply Prod.ext
        · apply Fin.ext; dsimp only; have hpv := congrArg Fin.val hp; dsimp only [p₂, p₂'] at hpv
          have hlt1 := H.2.1.isLt; have hlt2 := H'.2.1.isLt; omega
        · exact hχ
      have hprob1 := single_user_pilot_prob_ge hρ0 hρ1 p₁ p₁' H.2.2.1 H'.2.2.1 2 2 (fun _ _ => rfl)
      have hprob2 := single_user_pilot_prob_ge hρ0 hρ1 p₂ p₂' H.2.2.2 H'.2.2.2 1 2 hcompat2
      have hsum_eq : ∑ ω : Fin n → PhasePilotDraw C,
          (piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0 hρ1)).pmf ω *
            (if isDistinguishingAt ω H H' (D + s.val) (Nat.le_add_right D s.val) (by omega) then (1 : ℝ) else 0) =
          (∑ u₁ : Fin n → Bool × (Fin C → Fin 3),
            if (u₁ p₁).1 = true ∧ (u₁ p₁').1 = true ∧ (u₁ p₁).2 H.2.2.1 = 2 ∧ (u₁ p₁').2 H'.2.2.1 = 2 then
              (piProdDist (fun _ : Fin n => Q)).pmf u₁ else 0) *
          (∑ u₂ : Fin n → Bool × (Fin C → Fin 3),
            if (u₂ p₂).1 = true ∧ (u₂ p₂').1 = true ∧ (u₂ p₂).2 H.2.2.2 = 1 ∧ (u₂ p₂').2 H'.2.2.2 = 2 then
              (piProdDist (fun _ : Fin n => Q)).pmf u₂ else 0) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ fun ω => ?_
        rw [hpmf ω]; dsimp only [e]
        have hiff : isDistinguishingAt ω H H' (D + s.val) (Nat.le_add_right D s.val) (by omega) ↔
            ((ω p₁).1.1 = true ∧ (ω p₁').1.1 = true ∧ (ω p₁).1.2 H.2.2.1 = 2 ∧ (ω p₁').1.2 H'.2.2.1 = 2) ∧
            ((ω p₂).2.1 = true ∧ (ω p₂').2.1 = true ∧ (ω p₂).2.2 H.2.2.2 = 1 ∧ (ω p₂').2.2 H'.2.2.2 = 2) := by
          unfold isDistinguishingAt isMarkedAt; dsimp only [p₁, p₂, p₁', p₂']; rw [if_neg (not_not.mpr h1)]; tauto
        by_cases ha : (ω p₁).1.1 = true ∧ (ω p₁').1.1 = true ∧ (ω p₁).1.2 H.2.2.1 = 2 ∧ (ω p₁').1.2 H'.2.2.1 = 2 <;>
        by_cases hb : (ω p₂).2.1 = true ∧ (ω p₂').2.1 = true ∧ (ω p₂).2.2 H.2.2.2 = 1 ∧ (ω p₂').2.2 H'.2.2.2 = 2 <;>
        simp [hiff, ha, hb]
      rw [hsum_eq]
      have hnn1 : 0 ≤ ρ ^ 2 / 9 := by positivity
      calc ρ ^ 4 / 81 = (ρ ^ 2 / 9) * (ρ ^ 2 / 9) := by ring
        _ ≤ _ := mul_le_mul hprob1 hprob2 hnn1 (le_trans hnn1 hprob1)
  calc (ρ ^ 4 / 81) * ((n - D : ℕ) : ℝ) = ∑ _s : Fin (n - D), (ρ ^ 4 / 81) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun s _ => hterm s

/-- Union-bound existence of a deterministic sparse pilot draw `ω : Fin n → PhasePilotDraw C`
    satisfying both sparsity (`|A₁|, |A₂| < 2 ρ n`) and pairwise distinguishability
    (`distPilotCount hDn.le ω H H' > (ρ⁴ / 162) (n - D)` for all `H ≠ H'`). -/
theorem exists_good_pilot_draw (hmc : McDiarmid1989Input)
    {n D C : ℕ} (hn : 0 < n) (hDn : D < n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hunion :
      2 * Real.exp (-2 * (ρ * (n : ℝ)) ^ 2 / (n : ℝ)) +
        (((Fintype.card (PilotHyp D C) : ℝ) ^ 2) *
          Real.exp (-2 * ((ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ)))) < 1) :
    ∃ ω : Fin n → PhasePilotDraw C,
      ((maskSize1 ω : ℝ) < 2 * ρ * (n : ℝ)) ∧
      ((maskSize2 ω : ℝ) < 2 * ρ * (n : ℝ)) ∧
      (∀ H H' : PilotHyp D C, H ≠ H' →
        (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ) < (distPilotCount hDn.le ω H H' : ℝ)) := by
  classical
  let P := piProdDist (fun _ : Fin n => phasePilotDist C ρ hρ0.le hρ1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Event 1: maskSize1 ≥ 2 ρ n
  have hbad1 :
      @distProb _ _ P (fun ω => 2 * ρ * (n : ℝ) ≤ (maskSize1 ω : ℝ)) (Classical.decPred _) ≤
        Real.exp (-2 * (ρ * (n : ℝ)) ^ 2 / (n : ℝ)) := by
    have hS : (0 : ℝ) < ∑ _i : Fin n, (1 : ℝ) ^ 2 := by
      simp [hn_pos]
    have hmc1 := hmc.upper_tail (fun _ : Fin n => phasePilotDist C ρ hρ0.le hρ1)
      (fun ω => (maskSize1 ω : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun i ω ω' h => maskSize1_bounded_diff i ω ω' h)
      (ρ * (n : ℝ)) (by positivity) hS
    have hμ1 : distExpect P (fun ω => (maskSize1 ω : ℝ)) = ρ * (n : ℝ) :=
      expect_maskSize1 hρ0.le hρ1
    have hS_eq : (∑ _i : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
    rw [hμ1, hS_eq] at hmc1
    have heq : (fun ω : Fin n → PhasePilotDraw C => 2 * ρ * (n : ℝ) ≤ (maskSize1 ω : ℝ)) =
        (fun ω => ρ * (n : ℝ) + ρ * (n : ℝ) ≤ (maskSize1 ω : ℝ)) := by
      funext ω; ring_nf
    simpa only [heq] using hmc1
  -- Event 2: maskSize2 ≥ 2 ρ n
  have hbad2 :
      @distProb _ _ P (fun ω => 2 * ρ * (n : ℝ) ≤ (maskSize2 ω : ℝ)) (Classical.decPred _) ≤
        Real.exp (-2 * (ρ * (n : ℝ)) ^ 2 / (n : ℝ)) := by
    have hS : (0 : ℝ) < ∑ _i : Fin n, (1 : ℝ) ^ 2 := by
      simp [hn_pos]
    have hmc2 := hmc.upper_tail (fun _ : Fin n => phasePilotDist C ρ hρ0.le hρ1)
      (fun ω => (maskSize2 ω : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun i ω ω' h => maskSize2_bounded_diff i ω ω' h)
      (ρ * (n : ℝ)) (by positivity) hS
    have hμ2 : distExpect P (fun ω => (maskSize2 ω : ℝ)) = ρ * (n : ℝ) :=
      expect_maskSize2 hρ0.le hρ1
    have hS_eq : (∑ _i : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
    rw [hμ2, hS_eq] at hmc2
    have heq : (fun ω : Fin n → PhasePilotDraw C => 2 * ρ * (n : ℝ) ≤ (maskSize2 ω : ℝ)) =
        (fun ω => ρ * (n : ℝ) + ρ * (n : ℝ) ≤ (maskSize2 ω : ℝ)) := by
      funext ω; ring_nf
    simpa only [heq] using hmc2
  -- Event 3: for each H ≠ H', distPilotCount ≤ (ρ^4 / 162) (n - D)
  have hbad3 : ∀ H H' : PilotHyp D C, H ≠ H' →
      @distProb _ _ P
        (fun ω => (distPilotCount hDn.le ω H H' : ℝ) ≤ (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ))
        (Classical.decPred _) ≤
        Real.exp (-2 * ((ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ))) := fun H H' hne => by
    have hS : (0 : ℝ) < ∑ _i : Fin n, (4 : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; positivity
    have hmc3 := hmc.lower_tail (fun _ : Fin n => phasePilotDist C ρ hρ0.le hρ1)
      (fun ω => (distPilotCount hDn.le ω H H' : ℝ)) (fun _ => (4 : ℝ)) (fun _ => by norm_num)
      (fun i ω ω' h => distPilotCount_bounded_diff hDn.le H H' i ω ω' h)
      ((ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)) (by positivity) hS
    have hμ3 := expect_distPilotCount_ge hDn.le hρ0.le hρ1 hne
    have hS_eq : (∑ _i : Fin n, (4 : ℝ) ^ 2) = 16 * (n : ℝ) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    rw [hS_eq] at hmc3
    refine le_trans ?_ hmc3
    unfold distProb
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; linarith
    · exact P.nonneg ω
    · exact le_rfl
  -- Union bound: if every ω failed at least one condition, 1 = ∑ P.pmf ω < 1
  by_contra hall
  push_neg at hall
  have hcover : ∀ ω : Fin n → PhasePilotDraw C,
      P.pmf ω ≤
        (if 2 * ρ * (n : ℝ) ≤ (maskSize1 ω : ℝ) then P.pmf ω else 0) +
        (if 2 * ρ * (n : ℝ) ≤ (maskSize2 ω : ℝ) then P.pmf ω else 0) +
        ∑ H : PilotHyp D C, ∑ H' : PilotHyp D C,
          if H ≠ H' ∧ (distPilotCount hDn.le ω H H' : ℝ) ≤ (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)
          then P.pmf ω else 0 := fun ω => by
    have hnn : 0 ≤ P.pmf ω := P.nonneg ω
    have hsum_nn : 0 ≤ ∑ H : PilotHyp D C, ∑ H' : PilotHyp D C,
        if H ≠ H' ∧ (distPilotCount hDn.le ω H H' : ℝ) ≤ (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)
        then P.pmf ω else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
    by_cases h1 : 2 * ρ * (n : ℝ) ≤ (maskSize1 ω : ℝ)
    · rw [if_pos h1]
      have h2nn : 0 ≤ if 2 * ρ * (n : ℝ) ≤ (maskSize2 ω : ℝ) then P.pmf ω else 0 := by
        split_ifs <;> linarith
      linarith
    · by_cases h2 : 2 * ρ * (n : ℝ) ≤ (maskSize2 ω : ℝ)
      · rw [if_neg h1, if_pos h2]; linarith
      · push_neg at h1 h2
        obtain ⟨H, H', hne, hle⟩ := hall ω h1 h2
        rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), zero_add, zero_add]
        have hsingle : P.pmf ω ≤ ∑ H'₁ : PilotHyp D C,
            if H ≠ H'₁ ∧ (distPilotCount hDn.le ω H H'₁ : ℝ) ≤ (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)
            then P.pmf ω else 0 := by
          have := Finset.single_le_sum
            (f := fun H'₁ => if H ≠ H'₁ ∧ (distPilotCount hDn.le ω H H'₁ : ℝ) ≤ (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)
              then P.pmf ω else 0)
            (fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ H')
          simpa [hne, hle] using this
        have houter := Finset.single_le_sum
          (f := fun H₁ => ∑ H'₁ : PilotHyp D C,
            if H₁ ≠ H'₁ ∧ (distPilotCount hDn.le ω H₁ H'₁ : ℝ) ≤ (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)
            then P.pmf ω else 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ H)
        exact le_trans hsingle houter
  have h1_le : (1 : ℝ) ≤
      @distProb _ _ P (fun ω => 2 * ρ * (n : ℝ) ≤ (maskSize1 ω : ℝ)) (Classical.decPred _) +
      @distProb _ _ P (fun ω => 2 * ρ * (n : ℝ) ≤ (maskSize2 ω : ℝ)) (Classical.decPred _) +
      ∑ H : PilotHyp D C, ∑ H' : PilotHyp D C,
        if H ≠ H' then
          @distProb _ _ P
            (fun ω => (distPilotCount hDn.le ω H H' : ℝ) ≤ (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ))
            (Classical.decPred _)
        else 0 := by
    calc (1 : ℝ) = ∑ ω, P.pmf ω := P.sum_one.symm
      _ ≤ ∑ ω, ((if 2 * ρ * (n : ℝ) ≤ (maskSize1 ω : ℝ) then P.pmf ω else 0) +
          (if 2 * ρ * (n : ℝ) ≤ (maskSize2 ω : ℝ) then P.pmf ω else 0) +
          ∑ H : PilotHyp D C, ∑ H' : PilotHyp D C,
            if H ≠ H' ∧ (distPilotCount hDn.le ω H H' : ℝ) ≤ (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)
            then P.pmf ω else 0) := Finset.sum_le_sum fun ω _ => hcover ω
      _ = _ := by
        simp only [Finset.sum_add_distrib, distProb]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun H _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun H' _ => ?_
        by_cases hne : H ≠ H'
        · simp [hne]
        · simp [hne]
  have hsum3_le :
      (∑ H : PilotHyp D C, ∑ H' : PilotHyp D C,
        if H ≠ H' then
          @distProb _ _ P
            (fun ω => (distPilotCount hDn.le ω H H' : ℝ) ≤ (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ))
            (Classical.decPred _)
        else 0) ≤
      ((Fintype.card (PilotHyp D C) : ℝ) ^ 2) *
        Real.exp (-2 * ((ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ))) := by
    calc _ ≤ ∑ H : PilotHyp D C, ∑ H' : PilotHyp D C,
          Real.exp (-2 * ((ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ))) := by
          refine Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun H' _ => ?_
          split_ifs with hne
          · exact hbad3 H H' hne
          · positivity
      _ = ((Fintype.card (PilotHyp D C) : ℝ) ^ 2) *
          Real.exp (-2 * ((ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
