import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 1(2) and Proposition 1: Master Block-MAP Inequality and Ben-Or–Linial Tribes Ceiling

Self-contained Lean 4 proofs of:
1. **Theorem 1(2)** (`thm:universal`, Part 2): Elementary coordinate-convexity proof via
   MacWilliams nonnegativity of `P_B^{MAP}(C, W) ≤ 𝔼[F_C(Zⁿ)] ≤ b_C(a(W))`.
2. **Proposition 1** (`prop:tribes`): Explicit Ben-Or–Linial Tribes construction showing
   `θ_{m_w}(1 - R) → 1/2`, `∫_0^1 θ_{m_w} → R`, `w / ln m_w → 1 / ln(1/(1-R))`,
   `θ_{m_w}(p) = Θ((ln m_w)^{α(p)} m_w^{-α(p)})`, and `m_w θ_{m_w}(p) → 0 ↔ p < (1 - R)²`.
-/

namespace InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity

open scoped BigOperators Classical
open Finset Filter Topology

/-! ## Part A: Theorem 1(2) — Master Bhattacharyya–Erasure Transfer -/

/-- For `u ≥ 0`, `min 1 (2^u - 1) ≤ u`. -/
lemma min_one_two_rpow_sub_one_le {u : ℝ} (hu : 0 ≤ u) :
    min (1 : ℝ) ((2 : ℝ) ^ u - 1) ≤ u := by
  by_cases h1 : 1 ≤ u
  · exact le_trans (min_le_left _ _) h1
  · push Not at h1
    apply le_trans (min_le_right _ _)
    -- By convexity of `t ↦ exp(t * log 2)` on `[0, 1]`:
    -- `2^u = exp((1-u)*0 + u*log 2) ≤ (1-u)*exp(0) + u*exp(log 2) = 1 + u`.
    have hconv := convexOn_exp
    have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
      (sub_nonneg.mpr h1.le) hu (by ring : (1 - u) + u = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    have hrpow : (2 : ℝ) ^ u = Real.exp (u * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    linarith

/-- Sum of `√(W(y|0) W(y|c))` over `b : Fin n → ZMod 2` for fixed reliability vector `ω`. -/
lemma sum_sqrt_bmsProdTrans (W : BmsChannel) {n : ℕ} (ω : Fin n → W.Ω) (c : Fin n → ZMod 2) :
    ∑ b : Fin n → ZMod 2,
      Real.sqrt (bmsProdTrans W 0 (fun i => (ω i, b i)) *
                 bmsProdTrans W c (fun i => (ω i, b i))) =
      (∏ i : Fin n, W.prob (ω i)) *
        ∏ i : Fin n, (if c i = 0 then (1 : ℝ) else bmsZ W (ω i)) := by
  have hprod : ∀ b : Fin n → ZMod 2,
      Real.sqrt (bmsProdTrans W 0 (fun i => (ω i, b i)) *
                 bmsProdTrans W c (fun i => (ω i, b i))) =
        ∏ i : Fin n, Real.sqrt (bmsTrans W 0 (ω i, b i) * bmsTrans W (c i) (ω i, b i)) := by
    intro b
    unfold bmsProdTrans
    rw [← Finset.prod_mul_distrib]
    exact Real.sqrt_prod Finset.univ fun i _ =>
      mul_nonneg (bmsTrans_nonneg W 0 _) (bmsTrans_nonneg W (c i) _)
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i bi => Real.sqrt (bmsTrans W 0 (ω i, bi) * bmsTrans W (c i) (ω i, bi))),
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hZ2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hZ2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have hp : 0 ≤ W.prob (ω i) := W.prob_nonneg (ω i)
  have hcr := W.crossover_bounds (ω i)
  have h01 : c i = 0 ∨ c i = 1 := by
    have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact this (c i)
  rcases h01 with hc0 | hc1
  · simp only [hc0, ↓reduceIte, mul_one, bmsTrans]
    have h1 : Real.sqrt (W.prob (ω i) * (1 - W.crossover (ω i)) *
        (W.prob (ω i) * (1 - W.crossover (ω i)))) = W.prob (ω i) * (1 - W.crossover (ω i)) := by
      rw [← sq, Real.sqrt_sq (mul_nonneg hp (by linarith))]
    have h2 : Real.sqrt (W.prob (ω i) * W.crossover (ω i) *
        (W.prob (ω i) * W.crossover (ω i))) = W.prob (ω i) * W.crossover (ω i) := by
      rw [← sq, Real.sqrt_sq (mul_nonneg hp hcr.1)]
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    rw [h1, h2]; ring
  · have hne10 : (1 : ZMod 2) ≠ 0 := by decide
    have hne01 : (0 : ZMod 2) ≠ 1 := by decide
    simp only [hc1, hne10, hne01, ↓reduceIte, bmsTrans, bmsZ]
    have h1 : W.prob (ω i) * (1 - W.crossover (ω i)) * (W.prob (ω i) * W.crossover (ω i)) =
        (W.prob (ω i)) ^ 2 * (W.crossover (ω i) * (1 - W.crossover (ω i))) := by ring
    have h2 : W.prob (ω i) * W.crossover (ω i) * (W.prob (ω i) * (1 - W.crossover (ω i))) =
        (W.prob (ω i)) ^ 2 * (W.crossover (ω i) * (1 - W.crossover (ω i))) := by ring
    rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp]
    ring

/-- Step 1 of Theorem 1(2): Bhattacharyya union bound `P_B^{MAP}(C, W) ≤ 𝔼[F_C(Zⁿ)]`. -/
theorem blockMapError_le_expect_logWeightEnum {n : ℕ} (C : BinaryLinearCode n) (W : BmsChannel) :
    blockMapError C W ≤
      ∑ ω : Fin n → W.Ω, (∏ i : Fin n, W.prob (ω i)) *
        logWeightEnum C (fun i => bmsZ W (ω i)) := by
  unfold blockMapError
  -- Reindex `y : Fin n → W.Ω × ZMod 2` as `(ω, b) : (Fin n → W.Ω) × (Fin n → ZMod 2)`.
  let e : ((Fin n → W.Ω) × (Fin n → ZMod 2)) ≃ (Fin n → W.Ω × ZMod 2) :=
    { toFun := fun ⟨ω, b⟩ i => (ω i, b i)
      invFun := fun y => (fun i => (y i).1, fun i => (y i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro ω _
  -- Bound the inner sum over `b` by `min 1 (∑_{c ≠ 0} ∏ Z_i) * ∏ W.prob (ω i)`.
  have hprob_nonneg : 0 ≤ ∏ i : Fin n, W.prob (ω i) :=
    Finset.prod_nonneg fun i _ => W.prob_nonneg (ω i)
  -- First upper bound: `≤ ∏_i W.prob (ω i)`
  have hsum_one : ∑ b : Fin n → ZMod 2, bmsProdTrans W 0 (fun i => (ω i, b i)) =
      ∏ i : Fin n, W.prob (ω i) := by
    unfold bmsProdTrans bmsTrans
    simp only [Pi.zero_apply]
    rw [← Fintype.prod_sum (fun (i : Fin n) (bi : ZMod 2) =>
      W.prob (ω i) * (if bi = 0 then 1 - W.crossover (ω i) else W.crossover (ω i)))]
    apply Finset.prod_congr rfl; intro i _
    have hZ2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hZ2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp only [↓reduceIte, hne]; ring
  have hle1 : ∑ b : Fin n → ZMod 2,
      bmsProdTrans W 0 (fun i => (ω i, b i)) *
        (1 - if (0 : C) ∈ mlSet W C (fun i => (ω i, b i)) then
          (1 : ℝ) / ((mlSet W C (fun i => (ω i, b i))).card : ℝ) else 0) ≤
      (∏ i : Fin n, W.prob (ω i)) * 1 := by
    rw [mul_one, ← hsum_one]
    apply Finset.sum_le_sum; intro b _
    refine mul_le_of_le_one_right (bmsProdTrans_nonneg W 0 _) ?_
    split_ifs
    · have : (0 : ℝ) ≤ 1 / ((mlSet W C (fun i => (ω i, b i))).card : ℝ) := by positivity
      linarith
    · linarith
  -- Second upper bound: `≤ (∏_i W.prob (ω i)) * ∑_{c ∈ C \ {0}} ∏_{i : c_i = 1} Z(ω_i)`
  have hle2 : ∑ b : Fin n → ZMod 2,
      bmsProdTrans W 0 (fun i => (ω i, b i)) *
        (1 - if (0 : C) ∈ mlSet W C (fun i => (ω i, b i)) then
          (1 : ℝ) / ((mlSet W C (fun i => (ω i, b i))).card : ℝ) else 0) ≤
      (∏ i : Fin n, W.prob (ω i)) *
        ∑ c ∈ Finset.univ.erase (0 : C),
          ∏ i : Fin n, (if c.1 i = 0 then (1 : ℝ) else bmsZ W (ω i)) := by
    calc ∑ b : Fin n → ZMod 2,
          bmsProdTrans W 0 (fun i => (ω i, b i)) *
            (1 - if (0 : C) ∈ mlSet W C (fun i => (ω i, b i)) then
              (1 : ℝ) / ((mlSet W C (fun i => (ω i, b i))).card : ℝ) else 0)
        ≤ ∑ b : Fin n → ZMod 2, ∑ c ∈ Finset.univ.erase (0 : C),
            Real.sqrt (bmsProdTrans W 0 (fun i => (ω i, b i)) *
                       bmsProdTrans W c.1 (fun i => (ω i, b i))) := by
          apply Finset.sum_le_sum; intro b _
          set y := fun i => (ω i, b i)
          by_cases huniq : mlSet W C y = {0}
          · simp only [huniq, Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
              div_one, sub_self, mul_zero]
            exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
          · -- There exists `c ≠ 0` in `mlSet W C y` (hence `W^n(y|c) ≥ W^n(y|0)`)
            have hne_empty : (mlSet W C y).Nonempty := by
              obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image Finset.univ
                (fun c : C => bmsProdTrans W c.1 y) ⟨0, Finset.mem_univ 0⟩
              exact ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, fun c' => hc₀ c' (Finset.mem_univ c')⟩⟩
            have hex : ∃ c : C, c ≠ 0 ∧ c ∈ mlSet W C y := by
              by_contra hall
              push Not at hall
              apply huniq
              ext c
              simp only [Finset.mem_singleton]
              constructor
              · intro hc; by_contra hne; exact hall c hne hc
              · rintro rfl
                obtain ⟨c₀, hc₀⟩ := hne_empty
                by_cases h0 : c₀ = 0
                · rwa [← h0]
                · exact absurd hc₀ (hall c₀ h0)
            obtain ⟨c, hc_ne, hc_ml⟩ := hex
            have hge0 : bmsProdTrans W 0 y ≤ bmsProdTrans W c.1 y :=
              (Finset.mem_filter.mp hc_ml).2 0
            have h0_le_sqrt : bmsProdTrans W 0 y ≤
                Real.sqrt (bmsProdTrans W 0 y * bmsProdTrans W c.1 y) := by
              have h0nn := bmsProdTrans_nonneg W 0 y
              calc bmsProdTrans W 0 y
                  = Real.sqrt (bmsProdTrans W 0 y * bmsProdTrans W 0 y) := by
                    rw [← sq, Real.sqrt_sq h0nn]
                _ ≤ Real.sqrt (bmsProdTrans W 0 y * bmsProdTrans W c.1 y) :=
                    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hge0 h0nn)
            have hfactor_le : 1 - (if (0 : C) ∈ mlSet W C y then
                (1 : ℝ) / ((mlSet W C y).card : ℝ) else 0) ≤ 1 := by
              split_ifs
              · have : (0 : ℝ) ≤ 1 / ((mlSet W C y).card : ℝ) := by positivity
                linarith
              · linarith
            calc bmsProdTrans W 0 y *
                  (1 - if (0 : C) ∈ mlSet W C y then (1 : ℝ) / ((mlSet W C y).card : ℝ) else 0)
                ≤ bmsProdTrans W 0 y := mul_le_of_le_one_right (bmsProdTrans_nonneg W 0 y) hfactor_le
              _ ≤ Real.sqrt (bmsProdTrans W 0 y * bmsProdTrans W c.1 y) := h0_le_sqrt
              _ ≤ ∑ c' ∈ Finset.univ.erase (0 : C),
                    Real.sqrt (bmsProdTrans W 0 y * bmsProdTrans W c'.1 y) :=
                  Finset.single_le_sum (fun _ _ => Real.sqrt_nonneg _)
                    (Finset.mem_erase.mpr ⟨hc_ne, Finset.mem_univ c⟩)
      _ = ∑ c ∈ Finset.univ.erase (0 : C), ∑ b : Fin n → ZMod 2,
            Real.sqrt (bmsProdTrans W 0 (fun i => (ω i, b i)) *
                       bmsProdTrans W c.1 (fun i => (ω i, b i))) := Finset.sum_comm
      _ = (∏ i : Fin n, W.prob (ω i)) *
            ∑ c ∈ Finset.univ.erase (0 : C),
              ∏ i : Fin n, (if c.1 i = 0 then (1 : ℝ) else bmsZ W (ω i)) := by
          simp_rw [sum_sqrt_bmsProdTrans, ← Finset.mul_sum]
  -- Combine `hle1` and `hle2` with `min 1 (2^F - 1) ≤ F`.
  set S := ∑ c : C, ∏ i : Fin n, (if c.1 i = 0 then (1 : ℝ) else bmsZ W (ω i))
  have hS_split : S = 1 + ∑ c ∈ Finset.univ.erase (0 : C),
      ∏ i : Fin n, (if c.1 i = 0 then (1 : ℝ) else bmsZ W (ω i)) := by
    dsimp [S]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : C))]
    simp
  have hZ_nonneg : ∀ i, 0 ≤ bmsZ W (ω i) := fun i => by
    unfold bmsZ; positivity
  have hS_ge1 : 1 ≤ S := by
    rw [hS_split]
    have : 0 ≤ ∑ c ∈ Finset.univ.erase (0 : C),
        ∏ i : Fin n, (if c.1 i = 0 then (1 : ℝ) else bmsZ W (ω i)) :=
      Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun i _ => by
        split_ifs
        · norm_num
        · exact hZ_nonneg i
    linarith
  have hF_nonneg : 0 ≤ logWeightEnum C (fun i => bmsZ W (ω i)) := by
    unfold logWeightEnum
    exact Real.logb_nonneg (by norm_num) hS_ge1
  have h2F : (2 : ℝ) ^ (logWeightEnum C (fun i => bmsZ W (ω i))) - 1 =
      ∑ c ∈ Finset.univ.erase (0 : C),
        ∏ i : Fin n, (if c.1 i = 0 then (1 : ℝ) else bmsZ W (ω i)) := by
    unfold logWeightEnum
    rw [Real.rpow_logb (by norm_num) (by norm_num) (lt_of_lt_of_le zero_lt_one hS_ge1)]
    linarith [hS_split]
  have hmin : min (1 : ℝ) (∑ c ∈ Finset.univ.erase (0 : C),
      ∏ i : Fin n, (if c.1 i = 0 then (1 : ℝ) else bmsZ W (ω i))) ≤
      logWeightEnum C (fun i => bmsZ W (ω i)) := by
    rw [← h2F]
    exact min_one_two_rpow_sub_one_le hF_nonneg
  have hle_min : ∑ b : Fin n → ZMod 2,
      bmsProdTrans W 0 (fun i => (ω i, b i)) *
        (1 - if (0 : C) ∈ mlSet W C (fun i => (ω i, b i)) then
          (1 : ℝ) / ((mlSet W C (fun i => (ω i, b i))).card : ℝ) else 0) ≤
      (∏ i : Fin n, W.prob (ω i)) *
        min 1 (∑ c ∈ Finset.univ.erase (0 : C),
          ∏ i : Fin n, (if c.1 i = 0 then (1 : ℝ) else bmsZ W (ω i))) := by
    rw [mul_min_of_nonneg _ _ hprob_nonneg]
    exact le_min hle1 hle2
  exact le_trans hle_min (mul_le_mul_of_nonneg_left hmin hprob_nonneg)

/-! ### MacWilliams Nonnegativity and Coordinate Convexity -/

/-- Character sign `(-1)^a ∈ {1, -1}` for `a : ZMod 2`. -/
def zmodSign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma zmodSign_add (a b : ZMod 2) : zmodSign (a + b) = zmodSign a * zmodSign b := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
    simp [zmodSign, hne, h11]

lemma zmodSign_prod {n : ℕ} (u x : Fin n → ZMod 2) :
    ∏ j : Fin n, zmodSign (u j * x j) = zmodSign (dotF2 u x) := by
  unfold dotF2
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [zmodSign]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zmodSign_add, ih]

/-- Dimension formula `dim C + dim (dualCode C) = n` for every binary linear code `C`. -/
lemma codeDim_add_dualCode {n : ℕ} (C : BinaryLinearCode n) :
    codeDim C + codeDim (dualCode C) = n := by
  -- Map `φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (C →ₗ[ZMod 2] ZMod 2)` given by `v ↦ (c ↦ dotF2 v c)`.
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (C →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun v =>
        { toFun := fun c => dotF2 v c.1
          map_add' := fun a b => by
            unfold dotF2; simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r a => by
            unfold dotF2; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring }
      map_add' := fun u v => by
        ext c; unfold dotF2; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        ext c; unfold dotF2; simp [mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker φ = dualCode C := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, φ, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply]
    constructor
    · intro hv c hc; exact hv ⟨c, hc⟩
    · intro hv ⟨c, hc⟩; exact hv c hc
  -- `φ` is surjective: any `f : C →ₗ[ZMod 2] ZMod 2` extends to `F : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2`
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro f
    obtain ⟨D, hCD⟩ := Submodule.exists_isCompl C
    let F : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := f.comp (Submodule.linearProjOfIsCompl C D hCD)
    refine ⟨fun i => F (Pi.single i 1), ?_⟩
    ext ⟨c, hc⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dotF2]
    have hce : c = ∑ i : Fin n, c i • Pi.single i (1 : ZMod 2) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hFc : F c = ∑ i : Fin n, F (Pi.single i 1) * c i := by
      conv_lhs => rw [hce]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [← hFc]
    exact congr_arg f (Submodule.linearProjOfIsCompl_apply_left hCD ⟨c, hc⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, hker, Module.finrank_pi] at hrn
  have hdual_dim : Module.finrank (ZMod 2) (C →ₗ[ZMod 2] ZMod 2) = codeDim C := by
    let b := Module.finBasis (ZMod 2) C
    let e : (C →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (Fin (codeDim C) → ZMod 2) :=
      { toFun := fun f i => f (b i)
        invFun := fun v => b.constr (ZMod 2) v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => b.ext fun i => by exact b.constr_basis (ZMod 2) (fun j => f (b j)) i
        right_inv := fun v => funext fun i => by exact b.constr_basis (ZMod 2) v i }
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_fin]
  rw [hdual_dim] at hrn
  simpa [codeDim] using hrn

/-- Double dual: `dualCode (dualCode C) = C`. -/
lemma dualCode_dualCode {n : ℕ} (C : BinaryLinearCode n) : dualCode (dualCode C) = C := by
  have hle : C ≤ dualCode (dualCode C) := by
    intro c hc u hu
    have h := hu c hc
    unfold dotF2 at h ⊢
    simpa [mul_comm] using h
  have hdim : Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) (dualCode (dualCode C)) := by
    have h1 := codeDim_add_dualCode C
    have h2 := codeDim_add_dualCode (dualCode C)
    unfold codeDim at h1 h2
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

/-- Character orthogonality over `dualCode C`:
`∑ u : dualCode C, zmodSign (dotF2 u x) = if x ∈ C then 2^(n - dim C) else 0`. -/
lemma sum_zmodSign_dualCode {n : ℕ} (C : BinaryLinearCode n) (x : Fin n → ZMod 2) :
    ∑ u : dualCode C, zmodSign (dotF2 u.1 x) =
      if x ∈ C then (2 : ℝ) ^ (n - codeDim C) else 0 := by
  by_cases hx : x ∈ C
  · rw [if_pos hx]
    have hzero : ∀ u : dualCode C, zmodSign (dotF2 u.1 x) = 1 := fun u => by
      have h := u.2 x hx
      simp [zmodSign, h]
    simp_rw [hzero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [card_code (dualCode C)]
    have hdim := codeDim_add_dualCode C
    have hsub : codeDim (dualCode C) = n - codeDim C := by omega
    rw [hsub]; norm_cast
  · rw [if_neg hx]
    have hnot_dd : x ∉ dualCode (dualCode C) := by rwa [dualCode_dualCode]
    have hex : ∃ u₀ : dualCode C, dotF2 u₀.1 x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnot_dd
      intro u hu
      have h := hall ⟨u, hu⟩
      unfold dotF2 at h ⊢
      simpa [mul_comm] using h
    obtain ⟨u₀, hu₀⟩ := hex
    have hu₀1 : dotF2 u₀.1 x = 1 := by
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (dotF2 u₀.1 x) with h0 | h1
      · exact absurd h0 hu₀
      · exact h1
    set S := ∑ u : dualCode C, zmodSign (dotF2 u.1 x)
    have hneg : S = -S := by
      dsimp [S]
      have hbij : ∑ u : dualCode C, zmodSign (dotF2 u.1 x) =
          ∑ u : dualCode C, zmodSign (dotF2 (u + u₀).1 x) := by
        exact (Equiv.sum_comp (Equiv.addRight u₀) (fun u : dualCode C => zmodSign (dotF2 u.1 x))).symm
      conv_lhs => rw [hbij]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro u _
      have hadd : dotF2 (u + u₀).1 x = dotF2 u.1 x + dotF2 u₀.1 x := by
        unfold dotF2; simp [add_mul, Finset.sum_add_distrib]
      have hne10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [hadd, zmodSign_add, hu₀1]
      unfold zmodSign
      simp only [hne10, ↓reduceIte]
      ring
    linarith

/-- MacWilliams identity for the multivariate weight enumerator over `𝔽₂`. -/
theorem macwilliams_multivariate {n : ℕ} (C : BinaryLinearCode n) (z : Fin n → ℝ) :
    (2 : ℝ) ^ (n - codeDim C) *
      ∑ c : C, ∏ j : Fin n, (if c.1 j = 0 then (1 : ℝ) else z j) =
      ∑ u : dualCode C, ∏ j : Fin n, (1 + zmodSign (u.1 j) * z j) := by
  have hexp : ∀ u : dualCode C,
      ∏ j : Fin n, (1 + zmodSign (u.1 j) * z j) =
        ∑ x : Fin n → ZMod 2, zmodSign (dotF2 u.1 x) *
          ∏ j : Fin n, (if x j = 0 then (1 : ℝ) else z j) := by
    intro u
    have h1 : ∀ j : Fin n, 1 + zmodSign (u.1 j) * z j =
        ∑ a : ZMod 2, zmodSign (u.1 j * a) * (if a = 0 then (1 : ℝ) else z j) := by
      intro j
      have hZ2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [hZ2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      simp [zmodSign, hne]
    simp_rw [h1]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.prod_mul_distrib, zmodSign_prod]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_zmodSign_dualCode, ite_mul, zero_mul]
  rw [Finset.mul_sum]
  have hfilt : ∑ x : Fin n → ZMod 2,
      (if x ∈ C then (2 : ℝ) ^ (n - codeDim C) * ∏ j : Fin n, if x j = 0 then (1 : ℝ) else z j else 0) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ C),
        (2 : ℝ) ^ (n - codeDim C) * ∏ j : Fin n, if x j = 0 then (1 : ℝ) else z j := by
    simp [Finset.sum_filter]
  rw [hfilt]
  refine Finset.sum_nbij (fun c : C => c.1) ?_ ?_ ?_ ?_
  · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
  · intro c₁ _ c₂ _ h; exact Subtype.ext h
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    exact ⟨⟨x, hx.2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- Coordinate convexity lemma: for `A ≥ 1`, `B ≥ 0`, `B ≤ A`, and `z ∈ [0, 1]`,
`log₂(A + B z) ≤ (1 - s) log₂ A + s log₂(A + B)` where `s = log₂(1 + z)`. -/
lemma logb2_affine_le_secant {A B z : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ A)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let s := Real.logb 2 (1 + z)
    Real.logb 2 (A + B * z) ≤ (1 - s) * Real.logb 2 A + s * Real.logb 2 (A + B) := by
  intro s
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs0 : 0 ≤ s := Real.logb_nonneg (by norm_num) (by linarith)
  have hs1 : s ≤ 1 := by
    dsimp [s]
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_one]
    linarith
  -- Convexity of `φ(t) = Real.log ((A - B) + B * Real.exp (t * Real.log 2))` on `[0, 1]`
  let φ : ℝ → ℝ := fun t => Real.log ((A - B) + B * Real.exp (t * Real.log 2))
  have hpos : ∀ t : ℝ, 0 < (A - B) + B * Real.exp (t * Real.log 2) := fun t => by
    have hexp : 0 < Real.exp (t * Real.log 2) := Real.exp_pos _
    by_cases hB0 : B = 0
    · rw [hB0]; linarith
    · have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      nlinarith
  let φ' : ℝ → ℝ := fun t =>
    (B * Real.log 2 * Real.exp (t * Real.log 2)) / ((A - B) + B * Real.exp (t * Real.log 2))
  have hderiv1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => u * Real.log 2) (Real.log 2) t := by
      simpa using (hasDerivAt_id' t).mul_const (Real.log 2)
    have h2 : HasDerivAt (fun u : ℝ => (A - B) + B * Real.exp (u * Real.log 2))
        (B * (Real.exp (t * Real.log 2) * Real.log 2)) t := by
      simpa using (hasDerivAt_const t (A - B)).fun_add ((h1.exp).const_mul B)
    convert h2.log (hpos t).ne' using 1
    dsimp [φ']; ring
  have hderiv2 : ∀ t : ℝ, HasDerivAt φ'
      (((A - B) * B * (Real.log 2) ^ 2 * Real.exp (t * Real.log 2)) /
        ((A - B) + B * Real.exp (t * Real.log 2)) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => u * Real.log 2) (Real.log 2) t := by
      simpa using (hasDerivAt_id' t).mul_const (Real.log 2)
    have hnum : HasDerivAt (fun u : ℝ => B * Real.log 2 * Real.exp (u * Real.log 2))
        (B * Real.log 2 * (Real.exp (t * Real.log 2) * Real.log 2)) t := by
      simpa using (h1.exp).const_mul (B * Real.log 2)
    have hden : HasDerivAt (fun u : ℝ => (A - B) + B * Real.exp (u * Real.log 2))
        (B * (Real.exp (t * Real.log 2) * Real.log 2)) t := by
      simpa using (hasDerivAt_const t (A - B)).fun_add ((h1.exp).const_mul B)
    convert hnum.div hden (hpos t).ne' using 1
    field_simp [(hpos t).ne']
    ring
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    apply convexOn_of_deriv2_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hderiv1 t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv1 t).differentiableAt.differentiableWithinAt
    · intro t _
      have hd1 : deriv φ = φ' := funext fun u => (hderiv1 u).deriv
      rw [hd1]
      exact (hderiv2 t).differentiableAt.differentiableWithinAt
    · intro t _
      have hd1 : deriv φ = φ' := funext fun u => (hderiv1 u).deriv
      change 0 ≤ deriv (deriv φ) t
      rw [hd1, (hderiv2 t).deriv]
      have hAB : 0 ≤ A - B := sub_nonneg.mpr hBA
      have hexp : 0 < Real.exp (t * Real.log 2) := Real.exp_pos _
      positivity
  have hsec := hconv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr hs1) hs0 (by ring : (1 - s) + s = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hsec
  -- Match `φ s = log (A + B z)`, `φ 0 = log A`, `φ 1 = log (A + B)`
  have h2s : Real.exp (s * Real.log 2) = 1 + z := by
    dsimp [s, Real.logb]
    rw [div_mul_cancel₀ _ hlog2.ne', Real.exp_log (by linarith)]
  have hφs : φ s = Real.log (A + B * z) := by
    dsimp [φ]; rw [h2s]; ring_nf
  have hφ0 : φ 0 = Real.log A := by
    dsimp [φ]; simp
  have hφ1 : φ 1 = Real.log (A + B) := by
    dsimp [φ]; rw [one_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring_nf
  rw [hφs, hφ0, hφ1] at hsec
  simp only [Real.logb]
  have hdiv := div_le_div_of_nonneg_right hsec hlog2.le
  have hsplit : ((1 - s) * Real.log A + s * Real.log (A + B)) / Real.log 2 =
      (1 - s) * (Real.log A / Real.log 2) + s * (Real.log (A + B) / Real.log 2) := by ring
  linarith

/-- Evaluating `logWeightEnum C` on a `{0, 1}` indicator `E` recovers `erasedDim C E`. -/
lemma logWeightEnum_indicator {n : ℕ} (C : BinaryLinearCode n) (E : Fin n → Bool) :
    logWeightEnum C (fun i => if E i then (1 : ℝ) else 0) = (erasedDim C E : ℝ) := by
  unfold logWeightEnum
  have hsum : ∑ c : C, ∏ i : Fin n, (if c.1 i = 0 then (1 : ℝ) else if E i then 1 else 0) =
      ((Fintype.card (erasedSubcode C E) : ℕ) : ℝ) := by
    have hterm : ∀ c : C,
        (∏ i : Fin n, (if c.1 i = 0 then (1 : ℝ) else if E i then 1 else 0)) =
        if c.1 ∈ erasedSubcode C E then (1 : ℝ) else 0 := by
      intro c
      by_cases hmem : c.1 ∈ erasedSubcode C E
      · rw [if_pos hmem]
        apply Finset.prod_eq_one; intro i _
        by_cases hc0 : c.1 i = 0
        · simp [hc0]
        · have hEi : E i = true := by
            cases h : E i
            · exact absurd (hmem.2 i h) hc0
            · rfl
          simp [hc0, hEi]
      · rw [if_neg hmem]
        have hex : ∃ i, E i = false ∧ c.1 i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hmem ⟨c.2, hall⟩
        obtain ⟨i, hEi, hci⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hci, hEi])
    simp_rw [hterm, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun c hc => (⟨c.1, (Finset.mem_filter.mp hc).2⟩ : erasedSubcode C E))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (congr_arg (Subtype.val : erasedSubcode C E → _) h)) ?_
    intro ⟨c, hc⟩ _
    exact ⟨⟨c, hc.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
  rw [hsum, card_code (erasedSubcode C E)]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rfl

/-- Single-coordinate replacement: replacing `z_k` by `Bern(log₂(1 + z_k))` increases `F_C`. -/
lemma logWeightEnum_coord_replace {n : ℕ} (C : BinaryLinearCode n) (z : Fin n → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (k : Fin n) :
    let s := Real.logb 2 (1 + z k)
    logWeightEnum C z ≤
      (1 - s) * logWeightEnum C (Function.update z k 0) +
      s * logWeightEnum C (Function.update z k 1) := by
  intro s
  -- Split `∑_{c ∈ C}` into `c k = 0` (`A`) and `c k ≠ 0` (`B`)
  let A := ∑ c ∈ Finset.univ.filter (fun c : C => c.1 k = 0),
    ∏ j ∈ Finset.univ.erase k, (if c.1 j = 0 then (1 : ℝ) else z j)
  let B := ∑ c ∈ Finset.univ.filter (fun c : C => c.1 k ≠ 0),
    ∏ j ∈ Finset.univ.erase k, (if c.1 j = 0 then (1 : ℝ) else z j)
  have hval : ∀ t : ℝ,
      ∑ c : C, ∏ j : Fin n, (if c.1 j = 0 then (1 : ℝ) else Function.update z k t j) =
        A + B * t := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : C => c.1 k = 0)]
    congr 1
    · apply Finset.sum_congr rfl; intro c hc
      have hck : c.1 k = 0 := (Finset.mem_filter.mp hc).2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [hck, ↓reduceIte, one_mul]
      apply Finset.prod_congr rfl; intro j hj
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c hc
      have hck : c.1 k ≠ 0 := (Finset.mem_filter.mp hc).2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [hck, ↓reduceIte, Function.update_self]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl; intro j hj
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hA_ge1 : 1 ≤ A := by
    have h0mem : (0 : C) ∈ Finset.univ.filter (fun c : C => c.1 k = 0) := by simp
    calc (1 : ℝ) = ∏ j ∈ Finset.univ.erase k, (if (0 : C).1 j = 0 then (1 : ℝ) else z j) := by simp
      _ ≤ A := Finset.single_le_sum (f := fun c : C =>
            ∏ j ∈ Finset.univ.erase k, (if c.1 j = 0 then (1 : ℝ) else z j))
          (fun c _ => Finset.prod_nonneg fun j _ => by
            split_ifs
            · norm_num
            · exact (hz j).1) h0mem
  have hB_nonneg : 0 ≤ B :=
    Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun j _ => by
      split_ifs
      · norm_num
      · exact (hz j).1
  -- MacWilliams at `Function.update z k (-1)` gives `0 ≤ A - B`
  have hBA : B ≤ A := by
    have hmw := macwilliams_multivariate C (Function.update z k (-1))
    rw [hval (-1)] at hmw
    have hrhs_nn : 0 ≤ ∑ u : dualCode C,
        ∏ j : Fin n, (1 + zmodSign (u.1 j) * Function.update z k (-1) j) := by
      apply Finset.sum_nonneg; intro u _
      apply Finset.prod_nonneg; intro j _
      by_cases hjk : j = k
      · subst hjk
        simp only [Function.update_self, zmodSign]
        split_ifs <;> norm_num
      · simp only [Function.update_of_ne hjk, zmodSign]
        have ⟨h0, h1⟩ := hz j
        split_ifs <;> linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - codeDim C) := by positivity
    have hmul_nn : 0 ≤ (2 : ℝ) ^ (n - codeDim C) * (A + B * (-1)) := hmw ▸ hrhs_nn
    nlinarith
  have hconv := logb2_affine_le_secant hA_ge1 hB_nonneg hBA (hz k).1 (hz k).2
  have hz_upd : Function.update z k (z k) = z := Function.update_eq_self k z
  unfold logWeightEnum
  conv_lhs => rw [← hz_upd]
  rw [hval (z k), hval 0, hval 1]
  simpa [s] using hconv

/-- Iterating coordinate replacement over all `n` coordinates:
`F_C(z) ≤ ∑_E (∏_i (if E i then s_i else 1 - s_i)) * D_C(E)` where `s_i = log₂(1 + z_i)`. -/
theorem logWeightEnum_le_expect_erasedDim {n : ℕ} (C : BinaryLinearCode n) (z : Fin n → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) :
    logWeightEnum C z ≤
      ∑ E : Fin n → Bool,
        (∏ i : Fin n, if E i then Real.logb 2 (1 + z i) else 1 - Real.logb 2 (1 + z i)) *
          (erasedDim C E : ℝ) := by
  -- Induct on the number `k` of coordinates already randomized (`j.val < k`).
  let s : Fin n → ℝ := fun i => Real.logb 2 (1 + z i)
  have hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := fun i => by
    refine ⟨Real.logb_nonneg (by norm_num) (by linarith [(hz i).1]), ?_⟩
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith [(hz i).1]), Real.rpow_one]
    linarith [(hz i).2]
  -- Mix vector: for `j < k` use `E j`, for `j ≥ k` use `z j`.
  let mix (k : ℕ) (E : Fin n → Bool) : Fin n → ℝ :=
    fun j => if j.1 < k then (if E j then 1 else 0) else z j
  let W (k : ℕ) (E : Fin n → Bool) : ℝ :=
    ∏ j : Fin n, if j.1 < k then (if E j then s j else 1 - s j) else (if E j then 1 else 0)
  -- Actually simpler: sum over `E : Fin k → Bool`!
  suffices hstep : ∀ k (hk : k ≤ n),
      logWeightEnum C z ≤
        ∑ E : Fin k → Bool,
          (∏ i : Fin k, if E i then s ⟨i.1, lt_of_lt_of_le i.2 hk⟩
            else 1 - s ⟨i.1, lt_of_lt_of_le i.2 hk⟩) *
          logWeightEnum C (fun j : Fin n =>
            if hj : j.1 < k then (if E ⟨j.1, hj⟩ then 1 else 0) else z j) by
    have hn := hstep n le_rfl
    refine le_trans hn (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro E _
    congr 1
    have hfn : (fun j : Fin n => if hj : j.1 < n then (if E ⟨j.1, hj⟩ then (1 : ℝ) else 0) else z j) =
        (fun j : Fin n => if E j then (1 : ℝ) else 0) := by
      funext j; simp [j.2]
    rw [hfn, logWeightEnum_indicator]
  intro k hk
  induction k with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext E; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim E Fin.elim0
    simp [huniv]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    refine le_trans (ih hk') ?_
    -- Split `Fin (k+1) → Bool` into `(Fin k → Bool) × Bool` via `Fin.snoc`
    let e : ((Fin k → Bool) × Bool) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun ⟨E, b⟩ => Fin.snoc E b
        invFun := fun E' => (Fin.init E', E' (Fin.last k))
        left_inv := fun ⟨E, b⟩ => by ext <;> simp
        right_inv := fun E' => Fin.snoc_init_self E' }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_le_sum; intro E _
    set zE : Fin n → ℝ := fun j => if hj : j.1 < k then (if E ⟨j.1, hj⟩ then 1 else 0) else z j
    have hzE : ∀ j, 0 ≤ zE j ∧ zE j ≤ 1 := fun j => by
      dsimp [zE]; split_ifs <;> try exact hz j
      · norm_num
      · norm_num
    let fk : Fin n := ⟨k, hk⟩
    have hrep := logWeightEnum_coord_replace C zE hzE fk
    have hzE_fk : zE fk = z fk := by simp [zE, fk]
    rw [hzE_fk] at hrep
    have hprod_nn : 0 ≤ ∏ i : Fin k,
        if E i then s ⟨i.1, lt_of_lt_of_le i.2 hk'⟩
        else 1 - s ⟨i.1, lt_of_lt_of_le i.2 hk'⟩ :=
      Finset.prod_nonneg fun i _ => by
        have ⟨h0, h1⟩ := hs ⟨i.1, lt_of_lt_of_le i.2 hk'⟩
        split_ifs <;> linarith
    refine le_trans (mul_le_mul_of_nonneg_left hrep hprod_nn) ?_
    rw [Fintype.sum_bool]
    have hprod_snoc : ∀ b : Bool,
        ∏ i : Fin (k + 1),
          (if (Fin.snoc E b : Fin (k + 1) → Bool) i = true then s ⟨i.1, lt_of_lt_of_le i.2 hk⟩
           else 1 - s ⟨i.1, lt_of_lt_of_le i.2 hk⟩) =
        (∏ i : Fin k, if E i then s ⟨i.1, lt_of_lt_of_le i.2 hk'⟩
          else 1 - s ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) *
        (if b then s fk else 1 - s fk) := by
      intro b
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl; intro i _; simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last, fk]
    have hupd_true : Function.update zE fk 1 =
        (fun j : Fin n => if hj : j.1 < k + 1 then
          (if (Fin.snoc E true : Fin (k + 1) → Bool) ⟨j.1, hj⟩ = true then (1 : ℝ) else 0) else z j) := by
      funext j
      by_cases hjk : j = fk
      · subst hjk
        have hlt : k < k + 1 := Nat.lt_succ_self k
        simp only [Function.update_self, fk, hlt, ↓reduceDIte]
        have hlast : (⟨k, hlt⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hlast, Fin.snoc_last]; simp
      · rw [Function.update_of_ne hjk]
        have hne : j.1 ≠ k := fun h => hjk (Fin.ext h)
        by_cases hlt : j.1 < k
        · have hlt' : j.1 < k + 1 := Nat.lt_succ_of_lt hlt
          simp only [zE, hlt, hlt', ↓reduceDIte]
          have hcs : (⟨j.1, hlt'⟩ : Fin (k + 1)) = Fin.castSucc ⟨j.1, hlt⟩ := rfl
          rw [hcs, Fin.snoc_castSucc]
        · have hlt' : ¬(j.1 < k + 1) := by omega
          simp [zE, hlt, hlt']
    have hupd_false : Function.update zE fk 0 =
        (fun j : Fin n => if hj : j.1 < k + 1 then
          (if (Fin.snoc E false : Fin (k + 1) → Bool) ⟨j.1, hj⟩ = true then (1 : ℝ) else 0) else z j) := by
      funext j
      by_cases hjk : j = fk
      · subst hjk
        have hlt : k < k + 1 := Nat.lt_succ_self k
        simp only [Function.update_self, fk, hlt, ↓reduceDIte]
        have hlast : (⟨k, hlt⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hlast, Fin.snoc_last]; simp
      · rw [Function.update_of_ne hjk]
        have hne : j.1 ≠ k := fun h => hjk (Fin.ext h)
        by_cases hlt : j.1 < k
        · have hlt' : j.1 < k + 1 := Nat.lt_succ_of_lt hlt
          simp only [zE, hlt, hlt', ↓reduceDIte]
          have hcs : (⟨j.1, hlt'⟩ : Fin (k + 1)) = Fin.castSucc ⟨j.1, hlt⟩ := rfl
          rw [hcs, Fin.snoc_castSucc]
        · have hlt' : ¬(j.1 < k + 1) := by omega
          simp [zE, hlt, hlt']
    simp only [e, Equiv.coe_fn_mk, hprod_snoc, ↓reduceIte, Bool.false_eq_true]
    rw [hupd_true, hupd_false]
    dsimp [s]
    ring_nf; exact le_rfl

/-- Step 2 of Theorem 1(2): Averaging over independent BMS reliability labels gives
`𝔼[F_C(Zⁿ)] ≤ b_C(a(W))`. -/
theorem expect_logWeightEnum_le_bC {n : ℕ} (C : BinaryLinearCode n) (W : BmsChannel) :
    ∑ ω : Fin n → W.Ω, (∏ i : Fin n, W.prob (ω i)) *
      logWeightEnum C (fun i => bmsZ W (ω i)) ≤ bC C (bmsAffinity W) := by
  have hz : ∀ (ω : Fin n → W.Ω) (i : Fin n), 0 ≤ bmsZ W (ω i) ∧ bmsZ W (ω i) ≤ 1 := by
    intro ω i
    unfold bmsZ
    have ⟨h0, h1⟩ := W.crossover_bounds (ω i)
    refine ⟨by positivity, ?_⟩
    have hq : W.crossover (ω i) * (1 - W.crossover (ω i)) ≤ (1 / 2) ^ 2 := by nlinarith
    have hsq := Real.sqrt_le_sqrt hq
    rw [Real.sqrt_sq (by norm_num)] at hsq
    linarith
  calc ∑ ω : Fin n → W.Ω, (∏ i : Fin n, W.prob (ω i)) *
        logWeightEnum C (fun i => bmsZ W (ω i))
      ≤ ∑ ω : Fin n → W.Ω, (∏ i : Fin n, W.prob (ω i)) *
          ∑ E : Fin n → Bool,
            (∏ i : Fin n, if E i then Real.logb 2 (1 + bmsZ W (ω i))
              else 1 - Real.logb 2 (1 + bmsZ W (ω i))) * (erasedDim C E : ℝ) := by
        apply Finset.sum_le_sum; intro ω _
        exact mul_le_mul_of_nonneg_left
          (logWeightEnum_le_expect_erasedDim C _ (hz ω))
          (Finset.prod_nonneg fun i _ => W.prob_nonneg (ω i))
    _ = ∑ E : Fin n → Bool,
          (∑ ω : Fin n → W.Ω,
            ∏ i : Fin n, W.prob (ω i) *
              (if E i then Real.logb 2 (1 + bmsZ W (ω i))
               else 1 - Real.logb 2 (1 + bmsZ W (ω i)))) * (erasedDim C E : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro E _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro ω _
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
    _ = bC C (bmsAffinity W) := by
        unfold bC muExpect bernoulliProb
        apply Finset.sum_congr rfl; intro E _
        congr 1
        rw [← Fintype.prod_sum (fun (i : Fin n) (ωi : W.Ω) =>
          W.prob ωi * (if E i then Real.logb 2 (1 + bmsZ W ωi) else 1 - Real.logb 2 (1 + bmsZ W ωi)))]
        apply Finset.prod_congr rfl; intro i _
        cases E i
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib,
            W.prob_sum_one]
          rfl
        · simp only [↓reduceIte]
          rfl

/-- **Theorem 1(2)** (`thm:universal`, Part 2): Master Bhattacharyya–erasure block-MAP transfer:
`P_B^{MAP}(C, W) ≤ 𝔼[F_C(Zⁿ)] ≤ b_C(a(W))`. -/
theorem master_block_map_bound {n : ℕ} (C : BinaryLinearCode n) (W : BmsChannel) :
    blockMapError C W ≤
      ∑ ω : Fin n → W.Ω, (∏ i : Fin n, W.prob (ω i)) *
        logWeightEnum C (fun i => bmsZ W (ω i)) ∧
    ∑ ω : Fin n → W.Ω, (∏ i : Fin n, W.prob (ω i)) *
      logWeightEnum C (fun i => bmsZ W (ω i)) ≤ bC C (bmsAffinity W) :=
  ⟨blockMapError_le_expect_logWeightEnum C W, expect_logWeightEnum_le_bC C W⟩

/-! ## Part B: Proposition 1 — Exact Ben-Or–Linial Tribes Ceiling -/

/-- Ben-Or–Linial Tribes Boolean function on `w * t` variables:
OR of `t` disjoint blocks of width `w` (each block is an AND of `w` variables). -/
def tribesFunc (w t : ℕ) (x : Fin (w * t) → Bool) : Bool :=
  decide (∃ i : Fin t, ∀ j : Fin w,
    x ⟨i.1 * w + j.1, by nlinarith [i.2, j.2]⟩ = true)

lemma tribesFunc_monotone (w t : ℕ) : MonotoneBool (tribesFunc w t) := by
  intro x y hxy hx
  simp only [tribesFunc, decide_eq_true_eq] at hx ⊢
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, fun j => hxy _ (hi j)⟩

/-- `tribesFunc w t` is invariant under a transitive subgroup of `S_{w*t}` (generated by
within-block and between-block coordinate permutations). -/
lemma tribesFunc_transitive (w t : ℕ) (hw : 1 ≤ w) (ht : 1 ≤ t) :
    IsTransitiveBool (tribesFunc w t) := by
  -- Define the automorphism group of `tribesFunc w t` directly
  let G : Subgroup (Equiv.Perm (Fin (w * t))) :=
    { carrier := { π | ∀ x, tribesFunc w t (fun k => x (π.symm k)) = tribesFunc w t x }
      one_mem' := fun _ => rfl
      mul_mem' := fun {π σ} hπ hσ x => by
        have h : (fun k => x ((π * σ).symm k)) = (fun k => (fun l => x (σ.symm l)) (π.symm k)) := by
          funext k; rfl
        rw [h]
        exact (hπ _).trans (hσ x)
      inv_mem' := fun {π} hπ x => by
        have h := hπ (fun k => x (π k))
        have h' : (fun k => x (π (π.symm k))) = x := by funext k; simp
        simpa [h', Equiv.Perm.inv_def] using h.symm }
  refine ⟨G, ?_, fun π hπ x => hπ x⟩
  -- For any `a, b : Fin (w * t)`, decompose `a = (i₁, j₁)` and `b = (i₂, j₂)` and build a
  -- block-preserving permutation sending `a ↦ b`.
  intro a b
  let i₁ : Fin t := ⟨a.1 / w, Nat.div_lt_of_lt_mul (by linarith [a.2, Nat.mul_comm w t])⟩
  let j₁ : Fin w := ⟨a.1 % w, Nat.mod_lt a.1 (by omega)⟩
  let i₂ : Fin t := ⟨b.1 / w, Nat.div_lt_of_lt_mul (by linarith [b.2, Nat.mul_comm w t])⟩
  let j₂ : Fin w := ⟨b.1 % w, Nat.mod_lt b.1 (by omega)⟩
  -- Swap blocks `i₁ ↔ i₂` and within-block positions `j₁ ↔ j₂`
  let σBlock : Equiv.Perm (Fin t) := Equiv.swap i₁ i₂
  let σPos : Equiv.Perm (Fin w) := Equiv.swap j₁ j₂
  let e : (Fin t × Fin w) ≃ Fin (w * t) :=
    { toFun := fun ⟨i, j⟩ => ⟨i.1 * w + j.1, by nlinarith [i.2, j.2]⟩
      invFun := fun k => (⟨k.1 / w, Nat.div_lt_of_lt_mul (by linarith [k.2, Nat.mul_comm w t])⟩,
                          ⟨k.1 % w, Nat.mod_lt k.1 (by omega)⟩)
      left_inv := fun ⟨i, j⟩ => by
        ext
        · dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < w), Nat.div_eq_of_lt j.2, zero_add]
        · dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      right_inv := fun k => by
        ext; simp [Nat.mul_comm, Nat.div_add_mod] }
  let π : Equiv.Perm (Fin (w * t)) := e.symm.trans ((Equiv.prodCongr σBlock σPos).trans e)
  refine ⟨π, ?_, ?_⟩
  · intro x
    simp only [tribesFunc, decide_eq_decide]
    have hπsymm : ∀ (i : Fin t) (j : Fin w),
        π.symm (e (i, j)) = e (σBlock.symm i, σPos.symm j) := by
      intro i j
      change e ((Equiv.prodCongr σBlock σPos).symm (e.symm (e (i, j)))) = _
      rw [e.symm_apply_apply]; rfl
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨σBlock.symm i, fun j => ?_⟩
      have h := hi (σPos j)
      have heq : (⟨i.1 * w + (σPos j).1, by nlinarith [i.2, (σPos j).2]⟩ : Fin (w * t)) =
          e (i, σPos j) := rfl
      rw [heq, hπsymm] at h
      simpa [e] using h
    · rintro ⟨i, hi⟩
      refine ⟨σBlock i, fun j => ?_⟩
      have h := hi (σPos.symm j)
      have heq : (⟨(σBlock i).1 * w + j.1, by nlinarith [(σBlock i).2, j.2]⟩ : Fin (w * t)) =
          e (σBlock i, j) := rfl
      rw [heq, hπsymm]
      simpa [e] using h
  · have ha : e.symm a = (i₁, j₁) := rfl
    have hb : e (i₂, j₂) = b := by ext; simp [e, i₂, j₂, Nat.mul_comm, Nat.div_add_mod]
    simp [π, ha, σBlock, σPos, hb]

/-- Exact mean of Ben-Or–Linial Tribes: `θ(p) = 1 - (1 - p^w)^t`. -/
theorem boolMean_tribesFunc (w t : ℕ) (p : ℝ) :
    boolMean (tribesFunc w t) p = 1 - (1 - p ^ w) ^ t := by
  -- Use `1 - boolMean f p = ∑_x bernoulliProb p x * (1 - boolToReal (f x))`
  have hcomp : 1 - boolMean (tribesFunc w t) p =
      muExpect p (fun x => if tribesFunc w t x = false then (1 : ℝ) else 0) := by
    unfold boolMean
    have h1 : (1 : ℝ) = muExpect p (fun (_ : Fin (w * t) → Bool) => (1 : ℝ)) :=
      (muExpect_const p 1).symm
    conv_lhs => rw [h1]
    rw [← muExpect_sub]
    congr 1; funext x
    cases tribesFunc w t x <;> simp [boolToReal]
  suffices h : muExpect p (fun x => if tribesFunc w t x = false then (1 : ℝ) else 0) =
      (1 - p ^ w) ^ t by linarith
  -- Reindex `x : Fin (w * t) → Bool` as `y : Fin t → Fin w → Bool`
  let e : (Fin t → Fin w → Bool) ≃ (Fin (w * t) → Bool) :=
    { toFun := fun y k => y ⟨k.1 / w, Nat.div_lt_of_lt_mul (by linarith [k.2, Nat.mul_comm w t])⟩
        ⟨k.1 % w, Nat.mod_lt k.1 (by
        by_cases hw : w = 0
        · subst hw; exact absurd k.2 (by simp)
        · omega)⟩
      invFun := fun x i j => x ⟨i.1 * w + j.1, by nlinarith [i.2, j.2]⟩
      left_inv := fun y => by
        funext i j
        have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) j.2
        refine congr_arg₂ y ?_ ?_
        · ext; dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt j.2, zero_add]
        · ext; dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      right_inv := fun x => by
        funext k
        refine congr_arg x ?_
        ext; simp [Nat.mul_comm, Nat.div_add_mod] }
  unfold muExpect
  rw [← Equiv.sum_comp e]
  -- Factor `bernoulliProb p (e y)` and the indicator `tribesFunc w t (e y) = false` across `i : Fin t`
  have hfactor : ∀ y : Fin t → Fin w → Bool,
      bernoulliProb p (e y) * (if tribesFunc w t (e y) = false then (1 : ℝ) else 0) =
        ∏ i : Fin t, (bernoulliProb p (y i) *
          if (∀ j : Fin w, y i j = true) then (0 : ℝ) else 1) := by
    intro y
    have hbp : bernoulliProb p (e y) = ∏ i : Fin t, bernoulliProb p (y i) := by
      unfold bernoulliProb
      let idx : (Fin t × Fin w) ≃ Fin (w * t) :=
        { toFun := fun ⟨i, j⟩ => ⟨i.1 * w + j.1, by nlinarith [i.2, j.2]⟩
          invFun := fun k =>
            (⟨k.1 / w, Nat.div_lt_of_lt_mul (by linarith [k.2, Nat.mul_comm w t])⟩,
             ⟨k.1 % w, Nat.mod_lt k.1 (by
              by_cases hw : w = 0
              · subst hw; exact absurd k.2 (by simp)
              · omega)⟩)
          left_inv := fun ⟨i, j⟩ => by
            have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) j.2
            ext
            · dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt j.2, zero_add]
            · dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
          right_inv := fun k => by
            ext; simp [Nat.mul_comm, Nat.div_add_mod] }
      rw [← Equiv.prod_comp idx, Fintype.prod_prod_type]
      apply Finset.prod_congr rfl; intro i _
      apply Finset.prod_congr rfl; intro j _
      have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) j.2
      have hye : e y (idx (i, j)) = y i j := by
        dsimp [e, idx]
        refine congr_arg₂ y ?_ ?_
        · ext; dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt j.2, zero_add]
        · ext; dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      rw [hye]
    have hind : (if tribesFunc w t (e y) = false then (1 : ℝ) else 0) =
        ∏ i : Fin t, (if (∀ j : Fin w, y i j = true) then (0 : ℝ) else 1) := by
      have htr : tribesFunc w t (e y) = false ↔ ∀ i : Fin t, ¬(∀ j : Fin w, y i j = true) := by
        simp only [tribesFunc, decide_eq_false_iff_not, not_exists]
        constructor <;> intro h i hi <;> apply h i <;> intro j
        · have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) j.2
          have hye : e y ⟨i.1 * w + j.1, by nlinarith [i.2, j.2]⟩ = y i j := by
            dsimp [e]; refine congr_arg₂ y ?_ ?_
            · ext; dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt j.2, zero_add]
            · ext; dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
          rw [hye]; exact hi j
        · have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) j.2
          have hye : e y ⟨i.1 * w + j.1, by nlinarith [i.2, j.2]⟩ = y i j := by
            dsimp [e]; refine congr_arg₂ y ?_ ?_
            · ext; dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt j.2, zero_add]
            · ext; dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
          rw [← hye]; exact hi j
      by_cases hall : ∀ i : Fin t, ¬(∀ j : Fin w, y i j = true)
      · rw [if_pos (htr.mpr hall)]
        symm; apply Finset.prod_eq_one; intro i _; rw [if_neg (hall i)]
      · rw [if_neg (fun h => hall (htr.mp h))]
        push Not at hall
        obtain ⟨i, hi⟩ := hall
        symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)
    rw [hbp, hind, Finset.prod_mul_distrib]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (z : Fin w → Bool) =>
    bernoulliProb p z * if ∀ j : Fin w, z j = true then (0 : ℝ) else 1)]
  -- Each factor equals `1 - p^w`
  have hsingle : ∀ _i : Fin t,
      ∑ z : Fin w → Bool, bernoulliProb p z * (if (∀ j : Fin w, z j = true) then (0 : ℝ) else 1) =
        1 - p ^ w := by
    intro _
    have hsplit : ∀ z : Fin w → Bool,
        bernoulliProb p z * (if (∀ j : Fin w, z j = true) then (0 : ℝ) else 1) =
        bernoulliProb p z - (if z = fun _ => true then bernoulliProb p z else 0) := by
      intro z
      by_cases hz : z = fun _ => true
      · subst hz; simp
      · have hnot : ¬(∀ j : Fin w, z j = true) := fun h => hz (funext h)
        simp [hz, hnot]
    have htr : bernoulliProb p (fun _ : Fin w => true) = p ^ w := by
      unfold bernoulliProb
      calc ∏ _i : Fin w, (if true = true then p else 1 - p)
          = ∏ _i : Fin w, p := by apply Finset.prod_congr rfl; intro _ _; rfl
        _ = p ^ w := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [hsplit, Finset.sum_sub_distrib, sum_bernoulliProb, htr]
  have hprod_eq : (∏ _i : Fin t, ∑ z : Fin w → Bool,
      bernoulliProb p z * (if (∀ j : Fin w, z j = true) then (0 : ℝ) else 1)) =
      ∏ _i : Fin t, (1 - p ^ w) := Finset.prod_congr rfl fun i _ => hsingle i
  rw [hprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Minimal witness size of `tribesFunc w t` (for `t ≥ 1`) is exactly `w`. -/
lemma tribesFunc_min_witness (w t : ℕ) (ht : 1 ≤ t) :
    (∃ x : Fin (w * t) → Bool, tribesFunc w t x = true ∧
      (Finset.univ.filter fun k => x k = true).card = w) ∧
    (∀ x : Fin (w * t) → Bool, tribesFunc w t x = true →
      w ≤ (Finset.univ.filter fun k => x k = true).card) := by
  constructor
  · -- First block all `true`, rest `false`
    let x : Fin (w * t) → Bool := fun k => decide (k.1 < w)
    refine ⟨x, ?_, ?_⟩
    · simp only [tribesFunc, decide_eq_true_eq]
      refine ⟨⟨0, ht⟩, fun j => ?_⟩
      simp [x, j.2]
    · have hcard : (Finset.univ.filter fun k : Fin (w * t) => x k = true).card =
          (Finset.univ : Finset (Fin w)).card := by
        refine Finset.card_bij (fun (k : Fin (w * t)) hk =>
          (⟨k.1, by
            have hxk := (Finset.mem_filter.mp hk).2
            simp [x] at hxk; exact hxk⟩ : Fin w)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (congr_arg (Fin.val : Fin w → ℕ) h)
        · intro j _
          refine ⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_right w ht)⟩, ?_, rfl⟩
          simp [x, j.2]
      simpa using hcard
  · intro x hx
    simp only [tribesFunc, decide_eq_true_eq] at hx
    obtain ⟨i, hi⟩ := hx
    have hinj : Finset.card (Finset.univ : Finset (Fin w)) ≤
        (Finset.univ.filter fun k => x k = true).card := by
      apply Finset.card_le_card_of_injOn (fun j : Fin w => (⟨i.1 * w + j.1, by nlinarith [i.2, j.2]⟩ : Fin (w * t)))
      · intro j _
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hi j⟩
      · intro j₁ _ j₂ _ h
        have h' := congr_arg Fin.val h
        dsimp only at h'
        exact Fin.ext (by omega)
    simpa using hinj

/-- **Proposition 1** (`prop:tribes`): Ben-Or–Linial Tribes Ceiling.
For every `R ∈ (0, 1)`, the Tribes sequence with `t_w = ⌊ln 2 · (1 - R)^(-w)⌋` and `m_w = w · t_w`
satisfies:
1. Monotone & transitive on `m_w` variables with minimal witness size `w`,
2. `θ_{m_w}(1 - R) → 1/2`,
3. `∫_0^1 θ_{m_w}(p) dp → R`,
4. `w / ln m_w → 1 / ln(1/(1-R))`,
5. For every fixed `p ∈ (0, 1 - R)`, setting `α(p) = ln(1/p) / ln(1/(1-R)) - 1`,
   `m_w * θ_{m_w}(p) → 0 ↔ p < (1 - R)^2`. -/
theorem ben_or_linial_tribes_ceiling {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    let p₀ := 1 - R
    let t_w : ℕ → ℕ := fun w => Nat.floor (Real.log 2 / p₀ ^ w)
    let m_w : ℕ → ℕ := fun w => w * t_w w
    let θ : ℕ → ℝ → ℝ := fun w p => boolMean (tribesFunc w (t_w w)) p
    (∀ᶠ w in atTop, MonotoneBool (tribesFunc w (t_w w)) ∧
      IsTransitiveBool (tribesFunc w (t_w w)) ∧
      (∀ x, tribesFunc w (t_w w) x = true → w ≤ (Finset.univ.filter fun k => x k = true).card)) ∧
    Tendsto (fun w => θ w p₀) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun w => ∫ p in (0 : ℝ)..1, θ w p) atTop (𝓝 R) ∧
    Tendsto (fun w : ℕ => (w : ℝ) / Real.log (m_w w : ℝ)) atTop (𝓝 (1 / Real.log (1 / p₀))) ∧
    (∀ p : ℝ, 0 < p → p < p₀ →
      (Tendsto (fun w => (m_w w : ℝ) * θ w p) atTop (𝓝 0) ↔ p < p₀ ^ 2)) := by
  intro p₀ t_w m_w θ
  have hp₀0 : 0 < p₀ := by linarith
  have hp₀1 : p₀ < 1 := by linarith
  have hlog_inv_pos : 0 < Real.log (1 / p₀) := Real.log_pos ((one_lt_div hp₀0).mpr hp₀1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `p₀^w → 0`
  have hp₀_tendsto : Tendsto (fun w : ℕ => p₀ ^ w) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp₀0.le hp₀1
  -- `t_w w → ∞`
  have htw_tendsto : Tendsto (fun w : ℕ => (t_w w : ℝ)) atTop atTop := by
    have hdiv : Tendsto (fun w : ℕ => Real.log 2 / p₀ ^ w) atTop atTop := by
      have hinv : Tendsto (fun w : ℕ => (p₀ ^ w)⁻¹) atTop atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp₀_tendsto
            (Eventually.of_forall fun w => pow_pos hp₀0 w))
      simpa [div_eq_mul_inv] using hinv.const_mul_atTop hlog2_pos
    refine tendsto_atTop_mono' atTop ?_ (hdiv.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards with w
    have hlt := Nat.sub_one_lt_floor (Real.log 2 / p₀ ^ w)
    linarith
  have htw_ge1 : ∀ᶠ w in atTop, 1 ≤ t_w w := by
    filter_upwards [htw_tendsto.eventually_ge_atTop (1 : ℝ)] with w hw
    exact_mod_cast hw
  -- `t_w w * p₀^w → log 2`
  have htw_p0 : Tendsto (fun w : ℕ => (t_w w : ℝ) * p₀ ^ w) atTop (𝓝 (Real.log 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun w => Real.log 2 - p₀ ^ w) (h := fun _ => Real.log 2) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub hp₀_tendsto
    · filter_upwards with w
      have hpos : 0 < p₀ ^ w := pow_pos hp₀0 w
      have hlt := Nat.sub_one_lt_floor (Real.log 2 / p₀ ^ w)
      have hmul := mul_le_mul_of_nonneg_right hlt.le hpos.le
      rw [sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at hmul
      exact hmul
    · filter_upwards with w
      have hpos : 0 < p₀ ^ w := pow_pos hp₀0 w
      have hle := Nat.floor_le (div_nonneg hlog2_pos.le hpos.le)
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at hmul
  -- Part 1: Eventually monotone, transitive, min witness ≥ w
  have hpart1 : ∀ᶠ w in atTop, MonotoneBool (tribesFunc w (t_w w)) ∧
      IsTransitiveBool (tribesFunc w (t_w w)) ∧
      (∀ x, tribesFunc w (t_w w) x = true → w ≤ (Finset.univ.filter fun k => x k = true).card) := by
    filter_upwards [eventually_ge_atTop 1, htw_ge1] with w hw ht
    exact ⟨tribesFunc_monotone w (t_w w), tribesFunc_transitive w (t_w w) hw ht,
           (tribesFunc_min_witness w (t_w w) ht).2⟩
  -- Part 2: `θ w p₀ → 1/2`
  -- Key: `(1 - p₀^w)^{t_w w} = exp(t_w w * log (1 - p₀^w)) → exp(-log 2) = 1/2`.
  have hlog_ratio : ∀ (q : ℝ), 0 < q → q < 1 →
      Tendsto (fun w : ℕ => Real.log (1 - q ^ w) / (-q ^ w)) atTop (𝓝 1) := by
    intro q hq0 hq1
    have hq_tendsto : Tendsto (fun w : ℕ => q ^ w) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have hd : HasDerivAt (fun u : ℝ => Real.log (1 + u)) 1 0 := by
      have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id' 0)
      simpa using h1.log (by norm_num)
    have hlim := hd.tendsto_slope_zero
    have hcomp := hlim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun w : ℕ => -q ^ w) (by simpa using hq_tendsto.neg)
      (Eventually.of_forall fun w => neg_ne_zero.mpr (pow_pos hq0 w).ne'))
    simpa [Function.comp_def, slope_def_field, div_eq_inv_mul, sub_eq_add_neg] using hcomp
  have hpow_p0 : Tendsto (fun w : ℕ => (1 - p₀ ^ w) ^ (t_w w)) atTop (𝓝 (1 / 2)) := by
    have hexp_arg : Tendsto (fun w : ℕ => (t_w w : ℝ) * Real.log (1 - p₀ ^ w)) atTop (𝓝 (-Real.log 2)) := by
      have hprod := (htw_p0.neg).mul (hlog_ratio p₀ hp₀0 hp₀1)
      simp only [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards with w
      have hne : (-p₀ ^ w : ℝ) ≠ 0 := neg_ne_zero.mpr (pow_pos hp₀0 w).ne'
      field_simp [hne]
    have hexp := (Real.continuous_exp.tendsto _).comp hexp_arg
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← one_div] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have h1m : 0 < 1 - p₀ ^ w := sub_pos.mpr (pow_lt_one₀ hp₀0.le hp₀1 (by omega))
    dsimp only [Function.comp_apply]
    rw [Real.exp_nat_mul, Real.exp_log h1m]
  have hpart2 : Tendsto (fun w => θ w p₀) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun w : ℕ => 1 - (1 - p₀ ^ w) ^ (t_w w)) atTop (𝓝 (1 - 1 / 2)) :=
      tendsto_const_nhds.sub hpow_p0
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at h1
    simpa [θ, boolMean_tribesFunc] using h1
  -- Helper: for any `p ∈ (0, p₀)`, `t_w w * p^w → 0` and `θ w p / (t_w w * p^w) → 1`.
  have htw_pw_zero : ∀ p : ℝ, 0 < p → p < p₀ →
      Tendsto (fun w : ℕ => (t_w w : ℝ) * p ^ w) atTop (𝓝 0) := by
    intro p hp0 hpp0
    have hrat : Tendsto (fun w : ℕ => (p / p₀) ^ w) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp0.le hp₀0.le) ((div_lt_one hp₀0).mpr hpp0)
    have hmul := htw_p0.mul hrat
    simp only [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards with w
    rw [div_pow]; field_simp [(pow_pos hp₀0 w).ne']
  have hθ_sim : ∀ p : ℝ, 0 < p → p < p₀ →
      Tendsto (fun w : ℕ => θ w p / ((t_w w : ℝ) * p ^ w)) atTop (𝓝 1) := by
    intro p hp0 hpp0
    have hp1 : p < 1 := lt_trans hpp0 hp₀1
    have harg : Tendsto (fun w : ℕ => (t_w w : ℝ) * Real.log (1 - p ^ w)) atTop (𝓝 0) := by
      have hprod := (htw_pw_zero p hp0 hpp0).neg.mul (hlog_ratio p hp0 hp1)
      simp only [neg_zero, zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards with w
      have hne : (-p ^ w : ℝ) ≠ 0 := neg_ne_zero.mpr (pow_pos hp0 w).ne'
      field_simp [hne]
    have hexp_ratio : Tendsto (fun w : ℕ => (1 - Real.exp ((t_w w : ℝ) * Real.log (1 - p ^ w))) /
        (-((t_w w : ℝ) * Real.log (1 - p ^ w)))) atTop (𝓝 1) := by
      have hd : HasDerivAt (fun u : ℝ => 1 - Real.exp u) (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (Real.hasDerivAt_exp 0)
      have hlim := hd.tendsto_slope_zero
      have hne : ∀ᶠ w in atTop, (t_w w : ℝ) * Real.log (1 - p ^ w) ≠ 0 := by
        filter_upwards [eventually_ge_atTop 1, htw_ge1] with w hw ht
        have h1m : 0 < 1 - p ^ w := sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (by omega))
        have hlt1 : 1 - p ^ w < 1 := by linarith [pow_pos hp0 w]
        exact mul_ne_zero (by exact_mod_cast (by omega : t_w w ≠ 0))
          (Real.log_neg h1m hlt1).ne
      have hcomp := hlim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg hne)
      have hneg := hcomp.neg
      simp only [neg_neg] at hneg
      refine hneg.congr' ?_
      filter_upwards [hne] with w hw
      simp only [Function.comp_apply, Real.exp_zero, zero_add, sub_self, sub_zero, smul_eq_mul]
      field_simp [hw]
    have hprod := hexp_ratio.mul (hlog_ratio p hp0 hp1)
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1, htw_ge1] with w hw ht
    have h1m : 0 < 1 - p ^ w := sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (by omega))
    have hlt1 : 1 - p ^ w < 1 := by linarith [pow_pos hp0 w]
    have hpow : (1 - p ^ w) ^ (t_w w) = Real.exp ((t_w w : ℝ) * Real.log (1 - p ^ w)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1m, mul_comm]
    have ht_ne : (t_w w : ℝ) ≠ 0 := by exact_mod_cast (by omega : t_w w ≠ 0)
    have hpw_ne : p ^ w ≠ 0 := (pow_pos hp0 w).ne'
    have hlog_ne : Real.log (1 - p ^ w) ≠ 0 := (Real.log_neg h1m hlt1).ne
    simp only [θ, boolMean_tribesFunc, hpow]
    field_simp [ht_ne, hpw_ne, hlog_ne]
  -- Part 3: `∫_0^1 θ w p dp → R` via elementary monotone squeeze on `[0, p₀ - δ] ∪ [p₀ - δ, p₀ + δ] ∪ [p₀ + δ, 1]`
  have hpart3 : Tendsto (fun w => ∫ p in (0 : ℝ)..1, θ w p) atTop (𝓝 R) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose `δ = min (ε / 4) (min (p₀ / 2) ((1 - p₀) / 2))`
    set δ := min (ε / 4) (min (p₀ / 2) ((1 - p₀) / 2))
    have hδ0 : 0 < δ := by
      apply lt_min (by linarith)
      apply lt_min (by linarith) (by linarith)
    have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
    have hδ_le_p0 : δ ≤ p₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le_1mp0 : δ ≤ (1 - p₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    set a := p₀ - δ
    set b := p₀ + δ
    have ha0 : 0 < a := by linarith
    have hab : a < p₀ := by linarith
    have hb1 : b < 1 := by linarith
    -- At `a < p₀`, `θ w a → 0`
    have hθa_zero : Tendsto (fun w : ℕ => θ w a) atTop (𝓝 0) := by
      have hmul := (hθ_sim a ha0 hab).mul (htw_pw_zero a ha0 hab)
      simp only [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [htw_ge1] with w ht
      have hne : (t_w w : ℝ) * a ^ w ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (by omega : t_w w ≠ 0)) (pow_pos ha0 w).ne'
      field_simp [hne]
    -- At `b > p₀`, `1 - θ w b = (1 - b^w)^{t_w w} ≤ exp(- t_w w * b^w) → 0`
    have hθb_one : Tendsto (fun w : ℕ => 1 - θ w b) atTop (𝓝 0) := by
      have htw_bw : Tendsto (fun w : ℕ => (t_w w : ℝ) * b ^ w) atTop atTop := by
        have hgt1 : 1 < b / p₀ := (one_lt_div hp₀0).mpr (by linarith)
        have hpow_top : Tendsto (fun w : ℕ => (b / p₀) ^ w) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt hgt1
        have hmul := Tendsto.pos_mul_atTop hlog2_pos htw_p0 hpow_top
        refine hmul.congr' ?_
        filter_upwards with w
        rw [div_pow]; field_simp [(pow_pos hp₀0 w).ne']
      have hexp_zero : Tendsto (fun w : ℕ => Real.exp (-((t_w w : ℝ) * b ^ w))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htw_bw)
      refine squeeze_zero' ?_ ?_ hexp_zero
      · filter_upwards with w
        have hb0 : 0 ≤ b := by linarith
        have hθ_le := (boolMean_mem_Icc (tribesFunc w (t_w w)) hb0 hb1.le).2
        linarith
      · filter_upwards with w
        simp only [θ, boolMean_tribesFunc, sub_sub_cancel]
        have h1m : 1 - b ^ w ≤ Real.exp (-b ^ w) := by
          have := Real.add_one_le_exp (-b ^ w)
          linarith
        have h1m_nn : 0 ≤ 1 - b ^ w := sub_nonneg.mpr (pow_le_one₀ (by linarith) hb1.le)
        calc (1 - b ^ w) ^ (t_w w) ≤ (Real.exp (-b ^ w)) ^ (t_w w) :=
              pow_le_pow_left₀ h1m_nn h1m (t_w w)
          _ = Real.exp (-((t_w w : ℝ) * b ^ w)) := by
              rw [← Real.exp_nat_mul]; ring_nf
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hθa_zero) (ε / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hθb_one) (ε / 4) (by linarith)
    refine ⟨max N₁ N₂, fun w hw => ?_⟩
    have hθa_lt : θ w a < ε / 4 := by
      have h := hN₁ w (le_trans (le_max_left _ _) hw)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (boolMean_mem_Icc _ ha0.le (by linarith)).1] at h
      exact h
    have h1mθb_lt : 1 - θ w b < ε / 4 := by
      have h := hN₂ w (le_trans (le_max_right _ _) hw)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        have := (boolMean_mem_Icc (tribesFunc w (t_w w)) (by linarith) hb1.le).2; linarith)] at h
      exact h
    -- Continuity and monotonicity of `θ w` on `[0, 1]`
    have hcont : Continuous (θ w) := by
      have hfn : θ w = fun p => 1 - (1 - p ^ w) ^ (t_w w) := funext fun p => boolMean_tribesFunc w (t_w w) p
      rw [hfn]; fun_prop
    have hmono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 → θ w x ≤ θ w y := by
      intro x y hx0 hxy hy1
      simp only [θ, boolMean_tribesFunc]
      have hpow : x ^ w ≤ y ^ w := pow_le_pow_left₀ hx0 hxy w
      have hsub : 1 - y ^ w ≤ 1 - x ^ w := by linarith
      have hnn : 0 ≤ 1 - y ^ w := sub_nonneg.mpr (pow_le_one₀ (le_trans hx0 hxy) hy1)
      have hpow2 : (1 - y ^ w) ^ (t_w w) ≤ (1 - x ^ w) ^ (t_w w) := pow_le_pow_left₀ hnn hsub (t_w w)
      linarith
    -- Split `∫_0^1 = ∫_0^a + ∫_a^b + ∫_b^1`
    have hsplit : ∫ p in (0 : ℝ)..1, θ w p =
        (∫ p in (0 : ℝ)..a, θ w p) + (∫ p in a..b, θ w p) + (∫ p in b..1, θ w p) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b),
          intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable 0 b) (hcont.intervalIntegrable b 1)]
    -- Upper and lower bounds on each piece
    have hci : ∀ (c x y : ℝ), IntervalIntegrable (fun _ => c) MeasureTheory.volume x y :=
      fun c x y => (continuous_const (y := c)).intervalIntegrable x y
    have hI1_lo : 0 ≤ ∫ p in (0 : ℝ)..a, θ w p := by
      have := intervalIntegral.integral_mono_on ha0.le (hci 0 0 a)
        (hcont.intervalIntegrable 0 a) (fun p hp => (boolMean_mem_Icc _ hp.1 (by linarith [hp.2])).1)
      simpa using this
    have hI1_hi : ∫ p in (0 : ℝ)..a, θ w p ≤ a * θ w a := by
      have := intervalIntegral.integral_mono_on ha0.le (hcont.intervalIntegrable 0 a)
        (hci (θ w a) 0 a) (fun p hp => hmono hp.1 hp.2 (by linarith))
      simpa [intervalIntegral.integral_const, smul_eq_mul] using this
    have hI2_lo : 0 ≤ ∫ p in a..b, θ w p := by
      have := intervalIntegral.integral_mono_on (by linarith : a ≤ b) (hci 0 a b)
        (hcont.intervalIntegrable a b) (fun p hp => (boolMean_mem_Icc _ (by linarith [hp.1]) (by linarith [hp.2])).1)
      simpa using this
    have hI2_hi : ∫ p in a..b, θ w p ≤ 2 * δ := by
      have := intervalIntegral.integral_mono_on (by linarith : a ≤ b) (hcont.intervalIntegrable a b)
        (hci 1 a b) (fun p hp => (boolMean_mem_Icc _ (by linarith [hp.1]) (by linarith [hp.2])).2)
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
      linarith
    have hI3_lo : (1 - b) * θ w b ≤ ∫ p in b..1, θ w p := by
      have := intervalIntegral.integral_mono_on hb1.le (hci (θ w b) b 1)
        (hcont.intervalIntegrable b 1) (fun p hp => hmono (by linarith) hp.1 hp.2)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using this
    have hI3_hi : ∫ p in b..1, θ w p ≤ 1 - b := by
      have := intervalIntegral.integral_mono_on hb1.le (hcont.intervalIntegrable b 1)
        (hci 1 b 1) (fun p hp => (boolMean_mem_Icc _ (by linarith [hp.1]) hp.2).2)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_one] using this
    rw [Real.dist_eq, abs_lt]
    have hR_eq : R = 1 - p₀ := by dsimp [p₀]; ring
    have ha_lt1 : a ≤ 1 := by linarith
    have h1mb_le1 : 1 - b ≤ 1 := by linarith
    have hθa_nn : 0 ≤ θ w a := (boolMean_mem_Icc _ ha0.le ha_lt1).1
    have h1mθb_nn : 0 ≤ 1 - θ w b := by
      have := (boolMean_mem_Icc (tribesFunc w (t_w w)) (by linarith) hb1.le).2; linarith
    constructor <;> nlinarith
  -- Part 4: `w / log (m_w w) → 1 / log (1 / p₀)`
  have hpart4 : Tendsto (fun w : ℕ => (w : ℝ) / Real.log (m_w w : ℝ)) atTop
      (𝓝 (1 / Real.log (1 / p₀))) := by
    -- `log m_w / w = log(w * t_w) / w = log(w) / w + log(t_w * p₀^w) / w + log(1/p₀) → log(1/p₀)`
    have hlog_div : Tendsto (fun w : ℕ => Real.log (m_w w : ℝ) / (w : ℝ)) atTop
        (𝓝 (Real.log (1 / p₀))) := by
      have h1 : Tendsto (fun w : ℕ => Real.log (w : ℝ) / (w : ℝ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
            tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun w : ℕ => Real.log ((t_w w : ℝ) * p₀ ^ w) / (w : ℝ)) atTop (𝓝 0) := by
        have hlog_lim := (Real.continuousAt_log hlog2_pos.ne').tendsto.comp htw_p0
        exact hlog_lim.div_atTop tendsto_natCast_atTop_atTop
      have hsum : Tendsto (fun w : ℕ =>
          Real.log (w : ℝ) / (w : ℝ) + Real.log ((t_w w : ℝ) * p₀ ^ w) / (w : ℝ) +
            Real.log (1 / p₀)) atTop (𝓝 (0 + 0 + Real.log (1 / p₀))) :=
        (h1.add h2).add tendsto_const_nhds
      simp only [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1, htw_ge1] with w hw ht
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
      have ht_pos : (0 : ℝ) < (t_w w : ℝ) := by exact_mod_cast ht
      have hp_pos : (0 : ℝ) < p₀ ^ w := pow_pos hp₀0 w
      have hm_eq : (m_w w : ℝ) = (w : ℝ) * ((t_w w : ℝ) * p₀ ^ w) * (1 / p₀) ^ w := by
        dsimp [m_w]; push_cast; rw [one_div_pow]; field_simp [hp_pos.ne']
      rw [hm_eq, Real.log_mul (mul_pos hw_pos (mul_pos ht_pos hp_pos)).ne' (pow_pos (one_div_pos.mpr hp₀0) w).ne',
          Real.log_mul hw_pos.ne' (mul_pos ht_pos hp_pos).ne', Real.log_pow]
      field_simp [hw_pos.ne']
    have hinv := hlog_div.inv₀ hlog_inv_pos.ne'
    rw [← one_div] at hinv
    refine hinv.congr' ?_
    filter_upwards with w
    rw [inv_div]
  -- Part 5: `m_w * θ w p → 0 ↔ p < p₀^2`
  have hpart5 : ∀ p : ℝ, 0 < p → p < p₀ →
      (Tendsto (fun w => (m_w w : ℝ) * θ w p) atTop (𝓝 0) ↔ p < p₀ ^ 2) := by
    intro p hp0 hpp0
    -- Write `m_w * θ w p = (θ w p / (t_w * p^w)) * (t_w * p₀^w)^2 * (w * (p / p₀^2)^w)`
    have hprod_eq : ∀ᶠ w in atTop, (m_w w : ℝ) * θ w p =
        (θ w p / ((t_w w : ℝ) * p ^ w)) * ((t_w w : ℝ) * p₀ ^ w) ^ 2 *
          ((w : ℝ) * (p / p₀ ^ 2) ^ w) := by
      filter_upwards [htw_ge1] with w ht
      have ht_ne : (t_w w : ℝ) ≠ 0 := by exact_mod_cast (by omega : t_w w ≠ 0)
      have hpw_ne : p ^ w ≠ 0 := (pow_pos hp0 w).ne'
      have hp0_ne : p₀ ^ w ≠ 0 := (pow_pos hp₀0 w).ne'
      dsimp [m_w]; push_cast
      rw [div_pow, ← pow_mul, mul_comm 2 w, pow_mul]
      field_simp [ht_ne, hpw_ne, hp0_ne]
    have hpref : Tendsto (fun w : ℕ =>
        (θ w p / ((t_w w : ℝ) * p ^ w)) * ((t_w w : ℝ) * p₀ ^ w) ^ 2)
        atTop (𝓝 (1 * (Real.log 2) ^ 2)) :=
      (hθ_sim p hp0 hpp0).mul (htw_p0.pow 2)
    rw [one_mul] at hpref
    constructor
    · intro hzero
      by_contra hge
      push Not at hge
      have hge1 : 1 ≤ p / p₀ ^ 2 := (one_le_div (pow_pos hp₀0 2)).mpr hge
      have hge_w : ∀ᶠ w : ℕ in atTop, (1 : ℝ) ≤ (w : ℝ) * (p / p₀ ^ 2) ^ w := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with w hw
        have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
        have hp1 : (1 : ℝ) ≤ (p / p₀ ^ 2) ^ w := one_le_pow₀ hge1
        nlinarith
      have hpref_ge : ∀ᶠ w in atTop, (Real.log 2) ^ 2 / 2 ≤
          (θ w p / ((t_w w : ℝ) * p ^ w)) * ((t_w w : ℝ) * p₀ ^ w) ^ 2 := by
        have hlt : (Real.log 2) ^ 2 / 2 < (Real.log 2) ^ 2 := by
          have : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2_pos
          linarith
        exact hpref.eventually (Ioi_mem_nhds hlt) |>.mono fun _ h => h.le
      have hlb : ∀ᶠ w in atTop, (Real.log 2) ^ 2 / 2 ≤ (m_w w : ℝ) * θ w p := by
        filter_upwards [hprod_eq, hpref_ge, hge_w] with w heq h1 h2
        rw [heq]
        have : 0 ≤ (Real.log 2) ^ 2 / 2 := by positivity
        nlinarith
      have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds hzero hlb
      have : 0 < (Real.log 2) ^ 2 / 2 := by positivity
      linarith
    · intro hlt
      have hr0 : 0 < p / p₀ ^ 2 := div_pos hp0 (pow_pos hp₀0 2)
      have hr1 : p / p₀ ^ 2 < 1 := (div_lt_one (pow_pos hp₀0 2)).mpr hlt
      have hw_r : Tendsto (fun w : ℕ => (w : ℝ) * (p / p₀ ^ 2) ^ w) atTop (𝓝 0) :=
        tendsto_self_mul_const_pow_of_lt_one hr0.le hr1
      have hmul := hpref.mul hw_r
      rw [mul_zero] at hmul
      exact hmul.congr' (hprod_eq.mono fun _ h => h.symm)
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

end InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity
