import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Finset.Card

/-!
# Packing Numbers and Cost Envelope

Defines the unconstrained packing number `P(t)`, the cost-constrained packing number `P(t, b)`,
the polynomial packing growth hypothesis (eq. (1)), and the concave cost envelope `F(t, Γ)`
(eq. (2)) from Section II of `main.tex`, together with their monotonicity, concavity, and
Jensen growth bounds.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.IdentificationEntropy

/-- Logarithm of an extended natural number in `EReal` (sending `⊤ ↦ ⊤` and `k ↦ log k`). -/
noncomputable def logENat (n : ENat) : EReal :=
  match n with
  | ⊤ => ⊤
  | (k : ℕ) => (Real.log (k : ℝ) : EReal)

lemma logENat_coe (k : ℕ) : logENat (k : ENat) = (Real.log (k : ℝ) : EReal) := rfl

lemma logENat_top : logENat ⊤ = ⊤ := rfl

lemma logENat_mono {a b : ENat} (h : a ≤ b) : logENat a ≤ logENat b := by
  cases a with
  | top =>
    have hb : b = ⊤ := top_unique h
    subst hb; rfl
  | coe m =>
    cases b with
    | top => exact le_top
    | coe n =>
      have hmn : m ≤ n := Nat.cast_le.mp h
      by_cases hm : m = 0
      · subst hm
        by_cases hn : n = 0
        · subst hn; rfl
        · have h0 : Real.log ((0 : ℕ) : ℝ) = 0 := by simp
          rw [logENat_coe, logENat_coe, h0]
          exact EReal.coe_le_coe_iff.mpr (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
      · exact EReal.coe_le_coe_iff.mpr
          (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (Nat.cast_le.mpr hmn))

lemma logENat_nonneg {a : ENat} (ha : 1 ≤ a) : (0 : EReal) ≤ logENat a := by
  cases a with
  | top => exact le_top
  | coe k =>
    have hk : 1 ≤ k := Nat.cast_le.mp ha
    exact EReal.coe_le_coe_iff.mpr (Real.log_nonneg (by exact_mod_cast hk))

section PackingDefs

variable {X : Type*}

/-- A finite set `S` is a `t`-packing with respect to `h` if distinct points are at distance `≥ t`. -/
def IsPacking (h : X → X → ℝ) (t : ℝ) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → t ≤ h x y

/-- Unconstrained packing number `P(t) ∈ ℕ ∪ {∞}`. -/
noncomputable def packingNumber (h : X → X → ℝ) (t : ℝ) : ENat :=
  ⨆ (S : Finset X) (_ : IsPacking h t S), (S.card : ENat)

/-- A finite set `S` is a `(t, b)`-packing if it is a `t`-packing and every letter costs at most `b`. -/
def IsCostPacking (h : X → X → ℝ) (c : X → ℝ) (t b : ℝ) (S : Finset X) : Prop :=
  IsPacking h t S ∧ ∀ x ∈ S, c x ≤ b

/-- Cost-constrained packing number `P(t, b) ∈ ℕ ∪ {∞}`. -/
noncomputable def costPackingNumber (h : X → X → ℝ) (c : X → ℝ) (t b : ℝ) : ENat :=
  ⨆ (S : Finset X) (_ : IsCostPacking h c t b S), (S.card : ENat)

/-- Real-valued version of `P(t, b)` (exact whenever `P(t, b) < ⊤`). -/
noncomputable def costPackingReal (h : X → X → ℝ) (c : X → ℝ) (t b : ℝ) : ℝ :=
  ((costPackingNumber h c t b).toNat : ℝ)

/-- Polynomial packing growth condition (eq. (1) in `main.tex`):
`P(t, b) ≤ C (1 + b)^D t^{-D}` for all `0 < t < 1` and `b ≥ 0`, with fixed `C, D ≥ 1`. -/
def HasPolyPackingGrowth (h : X → X → ℝ) (c : X → ℝ) (C D : ℝ) : Prop :=
  1 ≤ C ∧ 1 ≤ D ∧
  ∀ t b : ℝ, 0 < t → t < 1 → 0 ≤ b →
    ∀ S : Finset X, IsCostPacking h c t b S →
      (S.card : ℝ) ≤ C * (1 + b) ^ D * t ^ (-D)

/-- Cost envelope `F(t, Γ)` (eq. (2) in `main.tex`):
`sup { ∑_j w_j log P(t, b_j) : ∑_j w_j b_j ≤ Γ }` over finite probability vectors `w` and `b_j ≥ 0`. -/
noncomputable def costEnvelope (h : X → X → ℝ) (c : X → ℝ) (t Γ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (k : ℕ) (w b : Fin k → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, 0 ≤ b j) ∧
    (∑ j, w j * b j ≤ Γ) ∧
    v = ∑ j, w j * Real.log (costPackingReal h c t (b j))}

lemma isPacking_antitone {h : X → X → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {S : Finset X}
    (hS : IsPacking h t₂ S) : IsPacking h t₁ S :=
  fun x hx y hy hne => le_trans ht (hS x hx y hy hne)

lemma packingNumber_antitone (h : X → X → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    packingNumber h t₂ ≤ packingNumber h t₁ := by
  refine iSup₂_le fun S hS => ?_
  exact le_iSup₂_of_le S (isPacking_antitone ht hS) le_rfl

lemma one_le_packingNumber [Nonempty X] (h : X → X → ℝ) (t : ℝ) :
    1 ≤ packingNumber h t := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hS : IsPacking h t {x₀} := by
    intro x hx y hy hne
    simp only [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  exact le_iSup₂_of_le {x₀} hS (by simp)

lemma costPackingNumber_antitone_t (h : X → X → ℝ) (c : X → ℝ) {t₁ t₂ b : ℝ} (ht : t₁ ≤ t₂) :
    costPackingNumber h c t₂ b ≤ costPackingNumber h c t₁ b := by
  refine iSup₂_le fun S hS => ?_
  exact le_iSup₂_of_le S ⟨isPacking_antitone ht hS.1, hS.2⟩ le_rfl

lemma costPackingNumber_monotone_b (h : X → X → ℝ) (c : X → ℝ) {t b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    costPackingNumber h c t b₁ ≤ costPackingNumber h c t b₂ := by
  refine iSup₂_le fun S hS => ?_
  exact le_iSup₂_of_le S ⟨hS.1, fun x hx => le_trans (hS.2 x hx) hb⟩ le_rfl

lemma one_le_costPackingNumber (h : X → X → ℝ) (c : X → ℝ) {x₀ : X} (hx₀ : c x₀ = 0)
    (t : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    1 ≤ costPackingNumber h c t b := by
  have hS : IsCostPacking h c t b {x₀} := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hne
      simp only [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hne
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      rw [hx, hx₀]; exact hb
  exact le_iSup₂_of_le {x₀} hS (by simp)

lemma costPackingNumber_le_of_growth {h : X → X → ℝ} {c : X → ℝ} {C D : ℝ}
    (hG : HasPolyPackingGrowth h c C D) {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hb : 0 ≤ b) :
    costPackingNumber h c t b ≤ (Nat.floor (C * (1 + b) ^ D * t ^ (-D)) : ENat) := by
  refine iSup₂_le fun S hS => ?_
  have hle := hG.2.2 t b ht0 ht1 hb S hS
  exact Nat.cast_le.mpr (Nat.le_floor hle)

lemma costPackingNumber_lt_top_of_growth {h : X → X → ℝ} {c : X → ℝ} {C D : ℝ}
    (hG : HasPolyPackingGrowth h c C D) {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hb : 0 ≤ b) :
    costPackingNumber h c t b < ⊤ :=
  lt_of_le_of_lt (costPackingNumber_le_of_growth hG ht0 ht1 hb) (WithTop.coe_lt_top _)

lemma costPackingReal_le_of_growth {h : X → X → ℝ} {c : X → ℝ} {C D : ℝ}
    (hG : HasPolyPackingGrowth h c C D) {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hb : 0 ≤ b) :
    costPackingReal h c t b ≤ C * (1 + b) ^ D * t ^ (-D) := by
  unfold costPackingReal
  have hle := costPackingNumber_le_of_growth hG ht0 ht1 hb
  have hnat : (costPackingNumber h c t b).toNat ≤ Nat.floor (C * (1 + b) ^ D * t ^ (-D)) := by
    have hlt := costPackingNumber_lt_top_of_growth hG ht0 ht1 hb
    have hcoe : ((costPackingNumber h c t b).toNat : ENat) = costPackingNumber h c t b :=
      ENat.coe_toNat hlt.ne
    rw [← hcoe] at hle
    exact Nat.cast_le.mp hle
  have hnonneg : 0 ≤ C * (1 + b) ^ D * t ^ (-D) := by
    have hC : 0 ≤ C := by linarith [hG.1]
    have h1 : 0 ≤ (1 + b) ^ D := Real.rpow_nonneg (by linarith) D
    have h2 : 0 ≤ t ^ (-D) := Real.rpow_nonneg ht0.le (-D)
    positivity
  exact le_trans (Nat.cast_le.mpr hnat) (Nat.floor_le hnonneg)

lemma one_le_costPackingReal {h : X → X → ℝ} {c : X → ℝ} {C D : ℝ}
    (hG : HasPolyPackingGrowth h c C D) {x₀ : X} (hx₀ : c x₀ = 0)
    {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hb : 0 ≤ b) :
    1 ≤ costPackingReal h c t b := by
  unfold costPackingReal
  have h1 := one_le_costPackingNumber h c hx₀ t hb
  have hlt := costPackingNumber_lt_top_of_growth hG ht0 ht1 hb
  have hcoe : ((costPackingNumber h c t b).toNat : ENat) = costPackingNumber h c t b :=
    ENat.coe_toNat hlt.ne
  rw [← hcoe] at h1
  exact_mod_cast (Nat.cast_le.mp h1)

lemma exists_costPacking_of_growth {h : X → X → ℝ} {c : X → ℝ} {C D : ℝ}
    (hG : HasPolyPackingGrowth h c C D) {x₀ : X} (hx₀ : c x₀ = 0)
    {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hb : 0 ≤ b) :
    ∃ S : Finset X, IsCostPacking h c t b S ∧ (S.card : ℝ) = costPackingReal h c t b := by
  have hlt := costPackingNumber_lt_top_of_growth hG ht0 ht1 hb
  set K : ℕ := (costPackingNumber h c t b).toNat
  have hK_eq : (K : ENat) = costPackingNumber h c t b := ENat.coe_toNat hlt.ne
  have hK_pos : 1 ≤ K := by
    have h1 := one_le_costPackingNumber h c hx₀ t hb
    rw [← hK_eq] at h1
    exact Nat.cast_le.mp h1
  -- Since `K = ⨆ S, S.card` in `ENat` and `K > 0`, some `S` must achieve `K` (otherwise `≤ K - 1`).
  by_contra hnone
  have hle : costPackingNumber h c t b ≤ ((K - 1 : ℕ) : ENat) := by
    refine iSup₂_le fun S hS => ?_
    have hS_le : S.card ≤ K := by
      have h1 : (S.card : ENat) ≤ (K : ENat) := by
        rw [hK_eq]
        exact le_iSup₂_of_le S hS le_rfl
      exact Nat.cast_le.mp h1
    have hS_ne : S.card ≠ K := by
      intro heq
      apply hnone
      refine ⟨S, hS, ?_⟩
      simp [costPackingReal, K, heq]
    exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (lt_of_le_of_ne hS_le hS_ne))
  rw [← hK_eq] at hle
  have hK_le : K ≤ K - 1 := Nat.cast_le.mp hle
  omega

/-- Jensen growth bound on the cost envelope:
`F(t, Γ) ≤ log C + D log (1 + Γ) + D log (1 / t)`. -/
lemma costEnvelope_bddAbove_and_le {h : X → X → ℝ} {c : X → ℝ} {C D : ℝ}
    (hG : HasPolyPackingGrowth h c C D) {x₀ : X} (hx₀ : c x₀ = 0)
    {t Γ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hΓ : 0 ≤ Γ) :
    BddAbove {v : ℝ | ∃ (k : ℕ) (w b : Fin k → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, w j * b j ≤ Γ) ∧
      v = ∑ j, w j * Real.log (costPackingReal h c t (b j))} ∧
    costEnvelope h c t Γ ≤ Real.log C + D * Real.log (1 + Γ) + D * Real.log (1 / t) := by
  have hC : 0 < C := by linarith [hG.1]
  have hD : 0 ≤ D := by linarith [hG.2.1]
  have hbound : ∀ v, (∃ (k : ℕ) (w b : Fin k → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, w j * b j ≤ Γ) ∧
      v = ∑ j, w j * Real.log (costPackingReal h c t (b j))) →
      v ≤ Real.log C + D * Real.log (1 + Γ) + D * Real.log (1 / t) := by
    rintro v ⟨k, w, b, hw0, hw1, hb0, hwb, rfl⟩
    have hterm : ∀ j : Fin k, Real.log (costPackingReal h c t (b j)) ≤
        Real.log C + D * Real.log (1 + b j) + D * Real.log (1 / t) := by
      intro j
      have hpos : 0 < costPackingReal h c t (b j) :=
        lt_of_lt_of_le zero_lt_one (one_le_costPackingReal hG hx₀ ht0 ht1 (hb0 j))
      have hle := costPackingReal_le_of_growth hG ht0 ht1 (hb0 j)
      have h1b : 0 < 1 + b j := by linarith [hb0 j]
      calc
        Real.log (costPackingReal h c t (b j))
          ≤ Real.log (C * (1 + b j) ^ D * t ^ (-D)) := Real.log_le_log hpos hle
        _ = Real.log C + D * Real.log (1 + b j) + (-D) * Real.log t := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul hC.ne' (by positivity),
              Real.log_rpow h1b, Real.log_rpow ht0]
        _ = Real.log C + D * Real.log (1 + b j) + D * Real.log (1 / t) := by
            rw [one_div, Real.log_inv]; ring
    -- Apply Jensen's inequality `∑ w_j log (1 + b_j) ≤ log (1 + Γ)` via `log r ≤ r - 1`.
    have hjensen : ∑ j : Fin k, w j * Real.log (1 + b j) ≤ Real.log (1 + Γ) := by
      have h1Γ : 0 < 1 + Γ := by linarith
      have hstep : ∀ j : Fin k,
          w j * (Real.log (1 + b j) - Real.log (1 + Γ)) ≤ w j * ((1 + b j) / (1 + Γ) - 1) := by
        intro j
        have h1b : 0 < 1 + b j := by linarith [hb0 j]
        have hlog := Real.log_le_sub_one_of_pos (div_pos h1b h1Γ)
        rw [Real.log_div h1b.ne' h1Γ.ne'] at hlog
        exact mul_le_mul_of_nonneg_left hlog (hw0 j)
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep j
      have hlhs : ∑ j : Fin k, w j * (Real.log (1 + b j) - Real.log (1 + Γ)) =
          (∑ j : Fin k, w j * Real.log (1 + b j)) - Real.log (1 + Γ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      have hrhs : ∑ j : Fin k, w j * ((1 + b j) / (1 + Γ) - 1) ≤ 0 := by
        have heq : ∑ j : Fin k, w j * ((1 + b j) / (1 + Γ) - 1) =
            (1 + ∑ j : Fin k, w j * b j) / (1 + Γ) - 1 := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
          congr 1
          have hdiv_eq : ∑ j : Fin k, w j * ((1 + b j) / (1 + Γ)) =
              (∑ j : Fin k, w j * (1 + b j)) / (1 + Γ) := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hdiv_eq]
          congr 1
          calc
            ∑ j : Fin k, w j * (1 + b j)
              = ∑ j : Fin k, (w j + w j * b j) := by
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = (∑ j : Fin k, w j) + ∑ j : Fin k, w j * b j := Finset.sum_add_distrib
            _ = 1 + ∑ j : Fin k, w j * b j := by rw [hw1]
        rw [heq]
        have hdiv : (1 + ∑ j : Fin k, w j * b j) / (1 + Γ) ≤ 1 :=
          (div_le_one h1Γ).mpr (by linarith)
        linarith
      linarith
    calc
      ∑ j : Fin k, w j * Real.log (costPackingReal h c t (b j))
        ≤ ∑ j : Fin k, w j * (Real.log C + D * Real.log (1 + b j) + D * Real.log (1 / t)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j) (hw0 j)
      _ = (∑ j : Fin k, w j) * Real.log C + D * (∑ j : Fin k, w j * Real.log (1 + b j)) +
          (∑ j : Fin k, w j) * (D * Real.log (1 / t)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1; congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = Real.log C + D * (∑ j : Fin k, w j * Real.log (1 + b j)) + D * Real.log (1 / t) := by
          rw [hw1, one_mul, one_mul]
      _ ≤ Real.log C + D * Real.log (1 + Γ) + D * Real.log (1 / t) := by
          linarith [mul_le_mul_of_nonneg_left hjensen hD]
  have hbdd : BddAbove {v : ℝ | ∃ (k : ℕ) (w b : Fin k → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, w j * b j ≤ Γ) ∧
      v = ∑ j, w j * Real.log (costPackingReal h c t (b j))} :=
    ⟨Real.log C + D * Real.log (1 + Γ) + D * Real.log (1 / t), hbound⟩
  refine ⟨hbdd, ?_⟩
  have hne : {v : ℝ | ∃ (k : ℕ) (w b : Fin k → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, w j * b j ≤ Γ) ∧
      v = ∑ j, w j * Real.log (costPackingReal h c t (b j))}.Nonempty := by
    refine ⟨Real.log (costPackingReal h c t 0), 1, fun _ => 1, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; norm_num
    · simp
    · intro _; rfl
    · simpa using hΓ
    · simp
  exact csSup_le hne hbound

lemma costEnvelope_nonneg {h : X → X → ℝ} {c : X → ℝ} {C D : ℝ}
    (hG : HasPolyPackingGrowth h c C D) {x₀ : X} (hx₀ : c x₀ = 0)
    {t Γ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hΓ : 0 ≤ Γ) :
    0 ≤ costEnvelope h c t Γ := by
  have hbdd := (costEnvelope_bddAbove_and_le hG hx₀ ht0 ht1 hΓ).1
  have hmem : Real.log (costPackingReal h c t 0) ∈
      {v : ℝ | ∃ (k : ℕ) (w b : Fin k → ℝ),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, 0 ≤ b j) ∧
        (∑ j, w j * b j ≤ Γ) ∧
        v = ∑ j, w j * Real.log (costPackingReal h c t (b j))} := by
    refine ⟨1, fun _ => 1, fun _ => 0, fun _ => zero_le_one, by simp, fun _ => le_rfl,
      by simpa using hΓ, by simp⟩
  have hlog0 : 0 ≤ Real.log (costPackingReal h c t 0) :=
    Real.log_nonneg (one_le_costPackingReal hG hx₀ ht0 ht1 le_rfl)
  exact le_trans hlog0 (le_csSup hbdd hmem)

lemma costEnvelope_antitone_t {h : X → X → ℝ} {c : X → ℝ} {C D : ℝ}
    (hG : HasPolyPackingGrowth h c C D) {x₀ : X} (hx₀ : c x₀ = 0)
    {t₁ t₂ Γ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) (ht₂ : t₂ < 1) (hΓ : 0 ≤ Γ) :
    costEnvelope h c t₂ Γ ≤ costEnvelope h c t₁ Γ := by
  have hbdd1 := (costEnvelope_bddAbove_and_le hG hx₀ ht₁ (lt_of_le_of_lt ht ht₂) hΓ).1
  have hne2 : {v : ℝ | ∃ (k : ℕ) (w b : Fin k → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, w j * b j ≤ Γ) ∧
      v = ∑ j, w j * Real.log (costPackingReal h c t₂ (b j))}.Nonempty :=
    ⟨Real.log (costPackingReal h c t₂ 0), 1, fun _ => 1, fun _ => 0, fun _ => zero_le_one,
      by simp, fun _ => le_rfl, by simpa using hΓ, by simp⟩
  refine csSup_le hne2 ?_
  rintro v ⟨k, w, b, hw0, hw1, hb0, hwb, rfl⟩
  have hle : ∑ j, w j * Real.log (costPackingReal h c t₂ (b j)) ≤
      ∑ j, w j * Real.log (costPackingReal h c t₁ (b j)) := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw0 j)
    have hpos2 : 0 < costPackingReal h c t₂ (b j) :=
      lt_of_lt_of_le zero_lt_one (one_le_costPackingReal hG hx₀ (lt_of_lt_of_le ht₁ ht) ht₂ (hb0 j))
    refine Real.log_le_log hpos2 ?_
    unfold costPackingReal
    have hlt1 := costPackingNumber_lt_top_of_growth hG ht₁ (lt_of_le_of_lt ht ht₂) (hb0 j)
    have hlt2 := costPackingNumber_lt_top_of_growth hG (lt_of_lt_of_le ht₁ ht) ht₂ (hb0 j)
    have hmono := costPackingNumber_antitone_t h c (b := b j) ht
    rw [← ENat.coe_toNat hlt1.ne, ← ENat.coe_toNat hlt2.ne] at hmono
    exact Nat.cast_le.mpr (Nat.cast_le.mp hmono)
  exact le_trans hle (le_csSup hbdd1 ⟨k, w, b, hw0, hw1, hb0, hwb, rfl⟩)

lemma costEnvelope_monotone_budget {h : X → X → ℝ} {c : X → ℝ} {C D : ℝ}
    (hG : HasPolyPackingGrowth h c C D) {x₀ : X} (hx₀ : c x₀ = 0)
    {t Γ₁ Γ₂ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hΓ₁ : 0 ≤ Γ₁) (hΓ : Γ₁ ≤ Γ₂) :
    costEnvelope h c t Γ₁ ≤ costEnvelope h c t Γ₂ := by
  have hbdd2 := (costEnvelope_bddAbove_and_le hG hx₀ ht0 ht1 (le_trans hΓ₁ hΓ)).1
  have hne1 : {v : ℝ | ∃ (k : ℕ) (w b : Fin k → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, w j * b j ≤ Γ₁) ∧
      v = ∑ j, w j * Real.log (costPackingReal h c t (b j))}.Nonempty :=
    ⟨Real.log (costPackingReal h c t 0), 1, fun _ => 1, fun _ => 0, fun _ => zero_le_one,
      by simp, fun _ => le_rfl, by simpa using hΓ₁, by simp⟩
  refine csSup_le hne1 ?_
  rintro v ⟨k, w, b, hw0, hw1, hb0, hwb, rfl⟩
  exact le_csSup hbdd2 ⟨k, w, b, hw0, hw1, hb0, le_trans hwb hΓ, rfl⟩

/-- Concavity scaling of `F(t, Γ)`: since `F(t, 0) ≥ 0` and `F` is concave in `Γ` by mixing,
`F(t, Γ + δ) ≤ (1 + δ / Γ) * F(t, Γ)` for `Γ > 0`, `δ ≥ 0`. -/
lemma costEnvelope_add_le {h : X → X → ℝ} {c : X → ℝ} {C D : ℝ}
    (hG : HasPolyPackingGrowth h c C D) {x₀ : X} (hx₀ : c x₀ = 0)
    {t Γ δ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hΓ : 0 < Γ) (hδ : 0 ≤ δ) :
    costEnvelope h c t (Γ + δ) ≤ (1 + δ / Γ) * costEnvelope h c t Γ := by
  have hΓδ : 0 < Γ + δ := by linarith
  set α : ℝ := Γ / (Γ + δ)
  have hα0 : 0 < α := div_pos hΓ hΓδ
  have hα1 : α ≤ 1 := (div_le_one hΓδ).mpr (by linarith)
  have hbddΓ := (costEnvelope_bddAbove_and_le hG hx₀ ht0 ht1 hΓ.le).1
  have hne := (⟨Real.log (costPackingReal h c t 0), 1, fun _ => 1, fun _ => 0, fun _ => zero_le_one,
      by simp, fun _ => le_rfl, by simpa using hΓδ.le, by simp⟩ :
    {v : ℝ | ∃ (k : ℕ) (w b : Fin k → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, w j * b j ≤ Γ + δ) ∧
      v = ∑ j, w j * Real.log (costPackingReal h c t (b j))}.Nonempty)
  -- Show `α * v ≤ F(t, Γ)` for every feasible `v` at budget `Γ + δ`, by mixing with weight `1 - α` at `b = 0`.
  have hstep : costEnvelope h c t (Γ + δ) * α ≤ costEnvelope h c t Γ := by
    have hle_sup : costEnvelope h c t (Γ + δ) ≤ costEnvelope h c t Γ / α := by
      refine csSup_le hne ?_
      rintro v ⟨k, w, b, hw0, hw1, hb0, hwb, rfl⟩
      rw [le_div_iff₀ hα0]
      let w' : Fin (k + 1) → ℝ := Fin.snoc (fun j => α * w j) (1 - α)
      let b' : Fin (k + 1) → ℝ := Fin.snoc b 0
      have hw'0 : ∀ j, 0 ≤ w' j := by
        intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [w', Fin.snoc_last]; linarith
        · intro i; simp only [w', Fin.snoc_castSucc]; exact mul_nonneg hα0.le (hw0 i)
      have hw'1 : ∑ j, w' j = 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [w', Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, hw1, mul_one]
        ring
      have hb'0 : ∀ j, 0 ≤ b' j := by
        intro j
        refine Fin.lastCases ?_ ?_ j
        · simp [b']
        · intro i; simp [b', hb0 i]
      have hwb' : ∑ j, w' j * b' j ≤ Γ := by
        rw [Fin.sum_univ_castSucc]
        simp only [w', b', Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
        have hsum : ∑ i : Fin k, α * w i * b i = α * ∑ i : Fin k, w i * b i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]
        calc
          α * ∑ i : Fin k, w i * b i ≤ α * (Γ + δ) := mul_le_mul_of_nonneg_left hwb hα0.le
          _ = Γ := by simp only [α]; field_simp [hΓδ.ne']
      have hval : ∑ j, w' j * Real.log (costPackingReal h c t (b' j)) ≥
          (∑ i, w i * Real.log (costPackingReal h c t (b i))) * α := by
        rw [Fin.sum_univ_castSucc]
        simp only [w', b', Fin.snoc_castSucc, Fin.snoc_last]
        have hlog0 : 0 ≤ Real.log (costPackingReal h c t 0) :=
          Real.log_nonneg (one_le_costPackingReal hG hx₀ ht0 ht1 le_rfl)
        have hlast : 0 ≤ (1 - α) * Real.log (costPackingReal h c t 0) :=
          mul_nonneg (by linarith) hlog0
        have hsum : ∑ i : Fin k, α * w i * Real.log (costPackingReal h c t (b i)) =
            (∑ i : Fin k, w i * Real.log (costPackingReal h c t (b i))) * α := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      exact le_trans hval (le_csSup hbddΓ ⟨k + 1, w', b', hw'0, hw'1, hb'0, hwb', rfl⟩)
    exact (le_div_iff₀ hα0).mp hle_sup
  have hinv : (1 + δ / Γ) * α = 1 := by
    simp only [α]
    field_simp [hΓ.ne', hΓδ.ne']
  calc
    costEnvelope h c t (Γ + δ)
      = (1 + δ / Γ) * (costEnvelope h c t (Γ + δ) * α) := by
        calc
          costEnvelope h c t (Γ + δ) = ((1 + δ / Γ) * α) * costEnvelope h c t (Γ + δ) := by
            rw [hinv, one_mul]
          _ = (1 + δ / Γ) * (costEnvelope h c t (Γ + δ) * α) := by ring
    _ ≤ (1 + δ / Γ) * costEnvelope h c t Γ :=
        mul_le_mul_of_nonneg_left hstep (by positivity)

end PackingDefs

end InfoTheory.PaperProofs.IdentificationEntropy
