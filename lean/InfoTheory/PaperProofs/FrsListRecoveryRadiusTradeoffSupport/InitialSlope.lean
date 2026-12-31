import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.DeltaBL
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.CoordConverse
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Theorem 7 (`thm:initial-slope`): Universal `Θ(log ℓ)` Initial-Slope Characterization

Formalizes Theorem 7 of `paper/frs-list-recovery-radius-tradeoff/main.tex`:
For all integers `ℓ, a ≥ 2`, with `M = ℓ^a` and `d = ⌊log₂ ℓ⌋ + 1 = A_log ℓ`:
1. `d * 2^(d-1) / (2^d - 1) * (1 - (2^d - 1) / M) ≤ μ_inf*(ℓ, a) ≤ μ_sup*(ℓ, a) ≤ d - β_{ℓ,M} / M < d`.
2. Ratio of `d` to the lower bound is `≤ 2` iff `ℓ^a ≥ 2^d * (2^d - 1)`, which holds for all
   `a ≥ 4, ℓ ≥ 2` and all `a = 3, ℓ ≥ 3`, and fails for `a = 2`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Filter Topology

/-- The normalized initial-slope quotient `((1 - ℓ/M) - ρ*(R, ℓ, a)) / R`. -/
def slopeQuot (ℓ a : ℕ) (R : ℝ) : ℝ :=
  ((1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ)) - rhoStar R ℓ a) / R

/-- Lower initial slope `μ_inf*(ℓ, a) = liminf_{R → 0⁺} ((1 - ℓ/M) - ρ*(R, ℓ, a)) / R`. -/
def muInf (ℓ a : ℕ) : ℝ :=
  liminf (slopeQuot ℓ a) (𝓝[>] (0 : ℝ))

/-- Upper initial slope `μ_sup*(ℓ, a) = limsup_{R → 0⁺} ((1 - ℓ/M) - ρ*(R, ℓ, a)) / R`. -/
def muSup (ℓ a : ℕ) : ℝ :=
  limsup (slopeQuot ℓ a) (𝓝[>] (0 : ℝ))

/-- Explicit hypercube-star `CoordConfig` for arbitrary `ℓ, a ≥ 2` over any finite field `F`
with `|F| > 2^d` (which holds whenever `F` is a large enough prime field; in fact `|F| ≥ r + 2`
suffices, and `r ≤ 2^d - 2`). -/
lemma exists_hypercube_star_coordConfig (ℓ a : ℕ) (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : 2 ^ (A_log ℓ) < Fintype.card F) :
    let d := A_log ℓ
    let M := ℓ ^ a
    let p := (M - 1) / (2 ^ d - 1)
    let r := (M - 1) % (2 ^ d - 1)
    (d * p) * ℓ + (p * d * 2 ^ (d - 1) + r) ≤ M * (d * p) ∧
    ∃ cfg : CoordConfig F (d * p) ℓ M,
      (d * p) * ℓ + (p * d * 2 ^ (d - 1) + r) ≤ cfg.totalCovered := by
  classical
  intro d M p r
  have hd2 : 2 ≤ d := by
    unfold d A_log
    have : 1 ≤ Nat.log 2 ℓ := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
    omega
  have h2d_lo : 2 ^ (d - 1) ≤ ℓ := by
    have : d - 1 = Nat.log 2 ℓ := by unfold d A_log; omega
    rw [this]; exact Nat.pow_log_le_self 2 (by omega)
  have h2d_hi : ℓ < 2 ^ d := by
    unfold d A_log
    exact Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have h2d_ge4 : 4 ≤ 2 ^ d := by
    have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd2
    norm_num at this; exact this
  have h2d1_pos : 0 < 2 ^ d - 1 := by omega
  have hM_ge4 : 4 ≤ M := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ ℓ ^ 2 := Nat.pow_le_pow_left hℓ 2
      _ ≤ ℓ ^ a := Nat.pow_le_pow_right (by omega) ha
  have hM_eq : M - 1 = p * (2 ^ d - 1) + r := by
    dsimp only [p, r]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hr_lt : r < 2 ^ d - 1 := Nat.mod_lt _ h2d1_pos
  have hp_pos : 1 ≤ p := by
    by_cases h22 : ℓ = 2 ∧ a = 2
    · rcases h22 with ⟨rfl, rfl⟩
      have hd_eq : d = 2 := by unfold d A_log; decide
      dsimp only [p, M]; rw [hd_eq]; decide
    · -- In all other cases M - 1 ≥ 2 * (2^d - 1) ≥ 2^d - 1
      have hM_big : 2 ^ d - 1 ≤ M - 1 := by
        have h1 : ℓ ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) ha
        by_cases hℓ2 : ℓ = 2
        · subst hℓ2
          have ha3 : 3 ≤ a := by omega
          have hd_eq : d = 2 := by unfold d A_log; decide
          have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
          dsimp only [M]; rw [hd_eq]; norm_num at this ⊢; omega
        · by_cases hℓ3 : ℓ = 3
          · subst hℓ3
            have hd_eq : d = 2 := by unfold d A_log; decide
            dsimp only [M]; rw [hd_eq]; omega
          · have hℓ4 : 4 ≤ ℓ := by omega
            have h2d_le : 2 ^ d ≤ 2 * ℓ := by
              have : 2 ^ d = 2 * 2 ^ (d - 1) := by
                cases hd_eq : d with
                | zero => omega
                | succ d' => simp [pow_succ, mul_comm]
              omega
            have hsq : 4 * ℓ ≤ ℓ ^ 2 := by nlinarith
            omega
      dsimp only [p]; exact Nat.div_pos hM_big h2d1_pos
  -- Stronger: either (ℓ = 2 ∧ a = 2 ∧ r = 0 ∧ p = 1) or p ≥ 2
  have hp_cases : (ℓ = 2 ∧ a = 2 ∧ p = 1 ∧ r = 0 ∧ d = 2) ∨ 2 ≤ p := by
    by_cases h22 : ℓ = 2 ∧ a = 2
    · left
      rcases h22 with ⟨rfl, rfl⟩
      have hd_eq : d = 2 := by unfold d A_log; decide
      refine ⟨rfl, rfl, ?_, ?_, hd_eq⟩
      · dsimp only [p, M]; rw [hd_eq]; decide
      · dsimp only [r, M]; rw [hd_eq]; decide
    · right
      have hM_big : 2 * (2 ^ d - 1) ≤ M - 1 := by
        have h1 : ℓ ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) ha
        by_cases hℓ2 : ℓ = 2
        · subst hℓ2
          have ha3 : 3 ≤ a := by omega
          have hd_eq : d = 2 := by unfold d A_log; decide
          have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
          dsimp only [M]; rw [hd_eq]; norm_num at this ⊢; omega
        · by_cases hℓ3 : ℓ = 3
          · subst hℓ3
            have hd_eq : d = 2 := by unfold d A_log; decide
            dsimp only [M]; rw [hd_eq]; omega
          · have hℓ4 : 4 ≤ ℓ := by omega
            have h2d_le : 2 ^ d ≤ 2 * ℓ := by
              have : 2 ^ d = 2 * 2 ^ (d - 1) := by
                cases hd_eq : d with
                | zero => omega
                | succ d' => simp [pow_succ, mul_comm]
              omega
            have hsq : 4 * ℓ ≤ ℓ ^ 2 := by nlinarith
            omega
      dsimp only [p]
      exact (Nat.le_div_iff_mul_le h2d1_pos).mpr hM_big
  -- Pick r distinct elements α_1, ..., α_r ∈ F \ {0, 1}
  have hF_ext : r ≤ (Finset.univ.erase (0 : F) |>.erase 1).card := by
    have h1 : ((Finset.univ.erase (0 : F)).erase 1).card ≥ Fintype.card F - 2 := by
      have ha : (Finset.univ.erase (0 : F)).card = Fintype.card F - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hb : ((Finset.univ.erase (0 : F)).erase 1).card ≥ (Finset.univ.erase (0 : F)).card - 1 :=
        Finset.pred_card_le_card_erase
      omega
    have hr_lt' : r < 2 ^ A_log ℓ - 1 := hr_lt
    omega
  obtain ⟨A_ext, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hF_ext
  have hA_ne01 : ∀ α ∈ A_ext, α ≠ 0 ∧ α ≠ 1 := fun α hα => by
    have h1 := hA_sub hα
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1, (Finset.mem_erase.mp h1).1⟩
  -- Build the M points in (Fin (d * p) → F):
  --   1) 0 (1 point)
  --   2) For each copy c : Fin p and nonzero bitmask b : {b : Fin d → Bool | ∃ j, b j = true},
  --      the vector supported on copy c's coordinates {c*d + j} with entries 0 or 1.
  --   3) For each α ∈ A_ext, the vector α • e_{0} (supported on coordinate 0).
  let D := d * p
  have hD_pos : 0 < D := Nat.mul_pos (by omega) hp_pos
  let copyVec (c : Fin p) (b : Fin d → Bool) : Fin D → F := fun idx =>
    if idx.val / d = c.val then
      if b ⟨idx.val % d, Nat.mod_lt _ (by omega)⟩ then 1 else 0
    else 0
  let extVec (α : F) : Fin D → F := fun idx => if idx.val = 0 then α else 0
  let nzBits : Finset (Fin d → Bool) := Finset.univ.filter fun b => b ≠ fun _ => false
  have hnzBits_card : nzBits.card = 2 ^ d - 1 := by
    have hcompl : nzBits = Finset.univ.erase (fun _ : Fin d => false) := by
      ext b; simp [nzBits]
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  let P_zero : Finset (Fin D → F) := {0}
  let P_cubes : Finset (Fin D → F) := (Finset.univ : Finset (Fin p)).biUnion fun c =>
    nzBits.image fun b => copyVec c b
  let P_ext : Finset (Fin D → F) := A_ext.image extVec
  let P : Finset (Fin D → F) := P_zero ∪ P_cubes ∪ P_ext
  -- Helper: coordinates of copyVec c b at ⟨c * d + j, _⟩ equal (if b j then 1 else 0)
  have hcopy_eval : ∀ (c : Fin p) (b : Fin d → Bool) (c' : Fin p) (j : Fin d),
      let idx : Fin D := ⟨c'.val * d + j.val, by
        have hc' := c'.isLt; have hj := j.isLt
        have : c'.val * d + d ≤ p * d := by
          rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right d (by omega)
        dsimp only [D]; linarith [mul_comm d p]⟩
      copyVec c b idx = if c' = c then (if b j then 1 else 0) else 0 := by
    intro c b c' j idx
    dsimp only [copyVec, idx]
    have hdiv : (c'.val * d + j.val) / d = c'.val := by
      rw [Nat.mul_comm c'.val d, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (c'.val * d + j.val) % d = j.val := by
      rw [Nat.mul_comm c'.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [hdiv]
    by_cases hcc : c' = c
    · subst hcc; simp [hmod]
    · have hne : c'.val ≠ c.val := fun h => hcc (Fin.ext h)
      simp [hcc, hne]
  -- Pairwise disjointness and exact cardinalities of P_zero, P_cubes, P_ext
  have hcopy_inj : ∀ c : Fin p, Function.Injective (copyVec c) := by
    intro c b₁ b₂ heq
    funext j
    have h1 := congrFun heq ⟨c.val * d + j.val, by
      have hc := c.isLt; have hj := j.isLt
      have : c.val * d + d ≤ p * d := by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right d (by omega)
      dsimp only [D]; linarith [mul_comm d p]⟩
    have hv1 := hcopy_eval c b₁ c j
    have hv2 := hcopy_eval c b₂ c j
    simp only [↓reduceIte] at hv1 hv2
    rw [hv1, hv2] at h1
    cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp [hb1, hb2] at h1 ⊢
  have hcopy_disj : ∀ c₁ c₂ : Fin p, c₁ ≠ c₂ →
      ∀ b₁ ∈ nzBits, ∀ b₂ ∈ nzBits, copyVec c₁ b₁ ≠ copyVec c₂ b₂ := by
    intro c₁ c₂ hne b₁ hb₁ b₂ _ heq
    have hnz : ∃ j : Fin d, b₁ j = true := by
      by_contra hall; push Not at hall
      have : b₁ = fun _ => false := funext fun j => by
        cases h : b₁ j; rfl; exact absurd h (hall j)
      exact (Finset.mem_filter.mp hb₁).2 this
    rcases hnz with ⟨j, hj⟩
    have h1 := congrFun heq ⟨c₁.val * d + j.val, by
      have hc := c₁.isLt; have hjl := j.isLt
      have : c₁.val * d + d ≤ p * d := by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right d (by omega)
      dsimp only [D]; linarith [mul_comm d p]⟩
    have hv1 := hcopy_eval c₁ b₁ c₁ j
    have hv2 := hcopy_eval c₂ b₂ c₁ j
    simp only [↓reduceIte, hj, ite_eq_right hne] at hv1 hv2
    rw [hv1, hv2] at h1; exact one_ne_zero h1
  have hP_cubes_card : P_cubes.card = p * (2 ^ d - 1) := by
    rw [Finset.card_biUnion (fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_image.mp hv1 with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨b₂, hb₂, heq⟩
      exact hcopy_disj c₁ c₂ hne b₁ hb₁ b₂ hb₂ heq.symm)]
    have hterm : ∀ c : Fin p, (nzBits.image (copyVec c)).card = 2 ^ d - 1 := fun c => by
      rw [Finset.card_image_of_injective _ (hcopy_inj c), hnzBits_card]
    simp [hterm]
  have hext_inj : Function.Injective extVec := fun α₁ α₂ h => by
    have h0 := congrFun h ⟨0, hD_pos⟩
    simpa [extVec] using h0
  have hP_ext_card : P_ext.card = r := by
    rw [Finset.card_image_of_injective _ hext_inj, hA_card]
  have hdisj_0_cubes : Disjoint P_zero P_cubes := by
    rw [Finset.disjoint_left]
    intro v hv0 hvc
    rw [Finset.mem_singleton] at hv0; subst hv0
    rcases Finset.mem_biUnion.mp hvc with ⟨c, _, hvimg⟩
    rcases Finset.mem_image.mp hvimg with ⟨b, hb, heq⟩
    have hnz : ∃ j : Fin d, b j = true := by
      by_contra hall; push Not at hall
      exact (Finset.mem_filter.mp hb).2 (funext fun j => by cases h : b j; rfl; exact absurd h (hall j))
    rcases hnz with ⟨j, hj⟩
    have h1 := congrFun heq ⟨c.val * d + j.val, by
      have hc := c.isLt; have hjl := j.isLt
      have : c.val * d + d ≤ p * d := by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right d (by omega)
      dsimp only [D]; linarith [mul_comm d p]⟩
    have hv1 := hcopy_eval c b c j
    simp only [↓reduceIte, hj] at hv1
    rw [hv1] at h1; exact one_ne_zero h1
  have hdisj_0c_ext : Disjoint (P_zero ∪ P_cubes) P_ext := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv2 with ⟨α, hα, rfl⟩
    obtain ⟨hα0, hα1⟩ := hA_ne01 α hα
    rcases Finset.mem_union.mp hv1 with hv0 | hvc
    · rw [Finset.mem_singleton] at hv0
      have h0 := congrFun hv0 ⟨0, hD_pos⟩
      simp [extVec] at h0; exact hα0 h0
    · rcases Finset.mem_biUnion.mp hvc with ⟨c, _, hvimg⟩
      rcases Finset.mem_image.mp hvimg with ⟨b, _, heq⟩
      have h0 := congrFun heq ⟨0, hD_pos⟩
      dsimp only [copyVec, extVec] at h0
      simp only [↓reduceIte] at h0
      split_ifs at h0
      · exact hα1 h0.symm
      · exact hα0 h0.symm
      · exact hα0 h0.symm
  have hP_card : P.card = M := by
    dsimp only [P]
    rw [Finset.card_union_of_disjoint hdisj_0c_ext, Finset.card_union_of_disjoint hdisj_0_cubes,
      Finset.card_singleton, hP_cubes_card, hP_ext_card]
    omega
  -- Now construct the size-ℓ fiber selection T j for each coordinate j : Fin D!
  -- For coordinate j = c * d + k (c : Fin p, k : Fin d):
  -- The projection π_j drops coordinate j.
  -- Every bitmask b_0 on {0..d-1}\{k} (2^{d-1} choices!) gives a size-2 fiber in copy c
  -- (pairing b_0 with bit k = 0 and bit k = 1), EXCEPT when j = 0 (c = 0, k = 0) and b_0 = all-0,
  -- where the fiber ALSO contains all r points of P_ext (so its size is 2 + r!).
  -- Plus all other copies c' ≠ c give (p - 1) * (2^d - 1) singleton fibers!
  -- Total fibers on coordinate j is 2^{d-1} + (p - 1) * (2^d - 1) ≥ ℓ!
  let π (j : Fin D) (v : Fin D → F) : Fin D → F := Function.update v j 0
  have hfib_ge_ℓ : ∀ j : Fin D, ℓ ≤ (P.image (π j)).card := by
    intro j
    -- Map (c' ≠ c, b ∈ nzBits) to π j (copyVec c' b), and (b' : Fin d → Bool with b' k = false) to π j (copyVec c b')
    let c₀ : Fin p := ⟨j.val / d, Nat.div_lt_of_lt_mul (by dsimp only [D] at j; linarith [j.isLt, mul_comm d p])⟩
    let k₀ : Fin d := ⟨j.val % d, Nat.mod_lt _ (by omega)⟩
    have hj_eq : j.val = c₀.val * d + k₀.val := by
      dsimp only [c₀, k₀]; linarith [Nat.div_add_mod j.val d, mul_comm d (j.val / d)]
    -- First, the 2^{d-1} fibers from copy c₀ (bit k₀ = false)
    let B₀ : Finset (Fin d → Bool) := Finset.univ.filter fun b => b k₀ = false
    have hB₀_card : B₀.card = 2 ^ (d - 1) := by
      let e : {b : Fin d → Bool // b k₀ = false} ≃ ((Finset.univ \ {k₀} : Finset (Fin d)) → Bool) :=
        { toFun := fun b i => b.val i.val
          invFun := fun f => ⟨fun i => if hi : i = k₀ then false else f ⟨i, by simp [hi]⟩, by simp⟩
          left_inv := fun b => by
            apply Subtype.ext; funext i; by_cases hi : i = k₀
            · subst hi; simp [b.property]
            · simp [hi]
          right_inv := fun f => by
            funext ⟨i, hi⟩
            have hne : i ≠ k₀ := by simp at hi; exact hi
            dsimp only; simp [hne] }
      have hcard_coe : Fintype.card {b : Fin d → Bool // b k₀ = false} = B₀.card := by
        rw [Fintype.card_subtype]
      rw [← hcard_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]
    -- Every b ∈ B₀ maps to π j (copyVec c₀ b) ∈ P.image (π j) (either b = all-0 → 0 ∈ P, or b ∈ nzBits → copyVec c₀ b ∈ P)
    have hB₀_mem : ∀ b ∈ B₀, copyVec c₀ b ∈ P := fun b _ => by
      by_cases h0 : b = fun _ => false
      · subst h0
        have hvec0 : copyVec c₀ (fun _ => false) = 0 := by funext i; simp [copyVec]
        rw [hvec0]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)⟩))
    have hB₀_pi_eq : ∀ b ∈ B₀, π j (copyVec c₀ b) = copyVec c₀ b := fun b hb => by
      funext i
      by_cases hij : i = j
      · subst i
        dsimp only [π]
        rw [Function.update_self]
        have h1 := hcopy_eval c₀ b c₀ k₀
        have hidx : (⟨c₀.val * d + k₀.val, by
          have hc := c₀.isLt; have hk := k₀.isLt
          have : c₀.val * d + d ≤ p * d := by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right d (by omega)
          dsimp only [D]; linarith [mul_comm d p]⟩ : Fin D) = j := Fin.ext hj_eq.symm
        simp only [↓reduceIte, (Finset.mem_filter.mp hb).2] at h1
        rw [← hidx]; exact h1.symm
      · exact Function.update_of_ne hij _ _
    have hB₀_img_sub : B₀.image (copyVec c₀) ⊆ P.image (π j) := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨copyVec c₀ b, hB₀_mem b hb, hB₀_pi_eq b hb⟩
    -- And every (c ≠ c₀, b ∈ nzBits) also maps to copyVec c b ∈ P.image (π j), disjoint from B₀.image (copyVec c₀)!
    let Other : Finset (Fin D → F) := (Finset.univ.erase c₀).biUnion fun c => nzBits.image (copyVec c)
    have hOther_pi : ∀ v ∈ Other, π j v = v := fun v hv => by
      rcases Finset.mem_biUnion.mp hv with ⟨c, hc, hvimg⟩
      rcases Finset.mem_image.mp hvimg with ⟨b, _, rfl⟩
      funext i
      by_cases hij : i = j
      · subst i
        dsimp only [π]
        rw [Function.update_self]
        dsimp only [copyVec]
        have hne : j.val / d ≠ c.val := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h.symm)
        simp [hne]
      · exact Function.update_of_ne hij _ _
    have hOther_sub : Other ⊆ P.image (π j) := fun v hv => by
      refine Finset.mem_image.mpr ⟨v, ?_, hOther_pi v hv⟩
      rcases Finset.mem_biUnion.mp hv with ⟨c, _, hvimg⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hvimg⟩))
    have hOther_disj : Disjoint (B₀.image (copyVec c₀)) Other := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨b₁, _, rfl⟩
      rcases Finset.mem_biUnion.mp hv2 with ⟨c, hc, hvimg⟩
      rcases Finset.mem_image.mp hvimg with ⟨b₂, hb₂, heq⟩
      have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
      by_cases hb10 : b₁ = fun _ => false
      · subst hb10
        have hvec0 : copyVec c₀ (fun _ => false) = 0 := by funext i; simp [copyVec]
        rw [hvec0] at heq
        exact Finset.disjoint_left.mp hdisj_0_cubes (Finset.mem_singleton_self 0)
          (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨b₂, hb₂, heq⟩⟩)
      · exact hcopy_disj c c₀ hne b₂ hb₂ b₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb10⟩) heq
    have hOther_card : Other.card = (p - 1) * (2 ^ d - 1) := by
      rw [Finset.card_biUnion (fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_image.mp hv1 with ⟨b₁, hb₁, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨b₂, hb₂, heq⟩
        exact hcopy_disj c₁ c₂ hne b₁ hb₁ b₂ hb₂ heq.symm)]
      have hterm : ∀ c ∈ Finset.univ.erase c₀, (nzBits.image (copyVec c)).card = 2 ^ d - 1 := fun c _ => by
        rw [Finset.card_image_of_injective _ (hcopy_inj c), hnzBits_card]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have htot_le : (B₀.image (copyVec c₀)).card + Other.card ≤ (P.image (π j)).card := by
      rw [← Finset.card_union_of_disjoint hOther_disj]
      exact Finset.card_le_card (Finset.union_subset hB₀_img_sub hOther_sub)
    rw [Finset.card_image_of_injective _ (hcopy_inj c₀), hB₀_card, hOther_card] at htot_le
    rcases hp_cases with ⟨rfl, rfl, hp1, _, hd2'⟩ | hp2
    · rw [hd2'] at htot_le; norm_num at htot_le; omega
    · have : 2 ^ (d - 1) + (2 ^ d - 1) ≥ 2 ^ d := by
        have : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      have : (2 ^ d - 1) ≤ (p - 1) * (2 ^ d - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
  -- Now for each j : Fin D, pick T j ⊆ P.image (π j) of size ℓ containing ALL 2^{d-1} copy-c₀ fibers!
  have hex_T : ∀ j : Fin D, ∃ T : Finset (Fin D → F),
      T ⊆ P.image (π j) ∧ T.card = ℓ ∧
      (∀ b : Fin d → Bool, b ⟨j.val % d, Nat.mod_lt _ (by omega)⟩ = false →
        copyVec ⟨j.val / d, Nat.div_lt_of_lt_mul (by dsimp only [D] at j; linarith [j.isLt, mul_comm d p])⟩ b ∈ T) := by
    intro j
    let c₀ : Fin p := ⟨j.val / d, Nat.div_lt_of_lt_mul (by dsimp only [D] at j; linarith [j.isLt, mul_comm d p])⟩
    let k₀ : Fin d := ⟨j.val % d, Nat.mod_lt _ (by omega)⟩
    let B₀ : Finset (Fin d → Bool) := Finset.univ.filter fun b => b k₀ = false
    let Core : Finset (Fin D → F) := B₀.image (copyVec c₀)
    have hCore_sub : Core ⊆ P.image (π j) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
      have hmemP : copyVec c₀ b ∈ P := by
        by_cases h0 : b = fun _ => false
        · subst h0
          have hvec0 : copyVec c₀ (fun _ => false) = 0 := by funext i; simp [copyVec]
          rw [hvec0]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)⟩))
      refine Finset.mem_image.mpr ⟨copyVec c₀ b, hmemP, ?_⟩
      funext i
      by_cases hij : i = j
      · subst i
        dsimp only [π]
        rw [Function.update_self]
        dsimp only [copyVec, c₀, k₀]
        simp only [↓reduceIte]
        rw [(Finset.mem_filter.mp hb).2]
        simp
      · exact Function.update_of_ne hij _ _
    have hCore_card : Core.card = 2 ^ (d - 1) := by
      rw [Finset.card_image_of_injective _ (hcopy_inj c₀)]
      let e : {b : Fin d → Bool // b k₀ = false} ≃ ((Finset.univ \ {k₀} : Finset (Fin d)) → Bool) :=
        { toFun := fun b i => b.val i.val
          invFun := fun f => ⟨fun i => if hi : i = k₀ then false else f ⟨i, by simp [hi]⟩, by simp⟩
          left_inv := fun b => by
            apply Subtype.ext; funext i; by_cases hi : i = k₀
            · subst hi; simp [b.property]
            · simp [hi]
          right_inv := fun f => by
            funext ⟨i, hi⟩
            have hne : i ≠ k₀ := by simp at hi; exact hi
            dsimp only; simp [hne] }
      have hcard_coe : Fintype.card {b : Fin d → Bool // b k₀ = false} = B₀.card := by
        rw [Fintype.card_subtype]
      rw [← hcard_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]
    have hrem : ℓ - 2 ^ (d - 1) ≤ (P.image (π j) \ Core).card := by
      rw [Finset.card_sdiff_of_subset hCore_sub, hCore_card]
      have := hfib_ge_ℓ j; omega
    obtain ⟨Extra, hExtra_sub, hExtra_card⟩ := Finset.exists_subset_card_eq hrem
    refine ⟨Core ∪ Extra, Finset.union_subset hCore_sub (le_trans hExtra_sub Finset.sdiff_subset), ?_, ?_⟩
    · have hdisj : Disjoint Core Extra :=
        Disjoint.mono_right hExtra_sub Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hCore_card, hExtra_card]; omega
    · intro b hb
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
  let T : Fin D → Finset (Fin D → F) := fun j => Classical.choose (hex_T j)
  have hT_spec : ∀ j : Fin D, T j ⊆ P.image (π j) ∧ (T j).card = ℓ ∧
      (∀ b : Fin d → Bool, b ⟨j.val % d, Nat.mod_lt _ (by omega)⟩ = false →
        copyVec ⟨j.val / d, Nat.div_lt_of_lt_mul (by dsimp only [D] at j; linarith [j.isLt, mul_comm d p])⟩ b ∈ T j) :=
    fun j => Classical.choose_spec (hex_T j)
  -- Compute exact hit count on each coordinate j:
  -- Each of the 2^{d-1} core fibers has size 2 (except j = 0, b = all-0 which has size 2 + r),
  -- and each of the remaining ℓ - 2^{d-1} fibers in T j \ Core has size 1!
  -- Wait: every fiber of P under π j has size ≥ 1, and each core fiber has size ≥ 2 (size ≥ 2 + r for j = 0, b = all-0).
  -- Actually, in CoordConfig we only need hG_le : D * ℓ + G ≤ ∑ j, (P.filter (π j · ∈ T j)).card!
  have hsum_ge : D * ℓ + (p * d * 2 ^ (d - 1) + r) ≤
      ∑ j : Fin D, (P.filter fun v => π j v ∈ T j).card := by
    -- For each j, (P.filter (π j · ∈ T j)).card = ∑ t ∈ T j, (P.filter (π j · = t)).card
    --   = ℓ + ∑ t ∈ T j, ((P.filter (π j · = t)).card - 1)
    --   ≥ ℓ + 2^{d-1} + (if j.val = 0 then r else 0)
    have hj_lb : ∀ j : Fin D,
        ℓ + 2 ^ (d - 1) + (if j.val = 0 then r else 0) ≤ (P.filter fun v => π j v ∈ T j).card := by
      intro j
      have hfib_eq := Finset.card_eq_sum_card_fiberwise
        (s := P.filter fun v => π j v ∈ T j) (t := T j) (f := π j)
        (fun v hv => Finset.mem_coe.mpr (Finset.mem_filter.mp hv).2)
      rw [hfib_eq]
      let c₀ : Fin p := ⟨j.val / d, Nat.div_lt_of_lt_mul (by dsimp only [D] at j; linarith [j.isLt, mul_comm d p])⟩
      let k₀ : Fin d := ⟨j.val % d, Nat.mod_lt _ (by omega)⟩
      let B₀ : Finset (Fin d → Bool) := Finset.univ.filter fun b => b k₀ = false
      let Core : Finset (Fin D → F) := B₀.image (copyVec c₀)
      have hCore_sub_T : Core ⊆ T j := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
        exact (hT_spec j).2.2 b (Finset.mem_filter.mp hb).2
      have hfib_pos : ∀ t ∈ T j, 1 ≤ ((P.filter fun v => π j v ∈ T j).filter fun v => π j v = t).card := by
        intro t ht
        rcases Finset.mem_image.mp ((hT_spec j).1 ht) with ⟨v, hvP, hvt⟩
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvP, hvt.symm ▸ ht⟩, hvt⟩⟩
      -- Every t = copyVec c₀ b ∈ Core has at least 2 preimages: copyVec c₀ b and copyVec c₀ (Function.update b k₀ true)
      have hfib_core : ∀ b ∈ B₀,
          2 ≤ ((P.filter fun v => π j v ∈ T j).filter fun v => π j v = copyVec c₀ b).card := by
        intro b hb
        let b1 : Fin d → Bool := Function.update b k₀ true
        have hb1_nz : b1 ∈ nzBits := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by
          have := congrFun h k₀; simp [b1] at this⟩
        have hv0_mem : copyVec c₀ b ∈ P := by
          by_cases h0 : b = fun _ => false
          · subst h0
            have hvec0 : copyVec c₀ (fun _ => false) = 0 := by funext i; simp [copyVec]
            rw [hvec0]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)⟩))
        have hv1_mem : copyVec c₀ b1 ∈ P :=
          Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ _, Finset.mem_image_of_mem _ hb1_nz⟩))
        have hpi0 : π j (copyVec c₀ b) = copyVec c₀ b := by
          funext i; by_cases hij : i = j
          · subst i; dsimp only [π]; rw [Function.update_self]; dsimp only [copyVec, c₀, k₀]
            simp only [↓reduceIte]; rw [(Finset.mem_filter.mp hb).2]; simp
          · exact Function.update_of_ne hij _ _
        have hpi1 : π j (copyVec c₀ b1) = copyVec c₀ b := by
          funext i; by_cases hij : i = j
          · subst i; dsimp only [π]; rw [Function.update_self]; dsimp only [copyVec, c₀, k₀]
            simp only [↓reduceIte]; rw [(Finset.mem_filter.mp hb).2]; simp
          · dsimp only [π]; rw [Function.update_of_ne hij]
            dsimp only [copyVec, b1]
            by_cases hdiv : i.val / d = c₀.val
            · simp only [hdiv, ↓reduceIte]
              have hmod_ne : (⟨i.val % d, Nat.mod_lt _ (by omega)⟩ : Fin d) ≠ k₀ := fun h => hij (Fin.ext (by
                have h1 : i.val % d = j.val % d := congrArg Fin.val h
                have h2 : i.val / d = j.val / d := hdiv
                rw [← Nat.div_add_mod i.val d, ← Nat.div_add_mod j.val d, h1, h2]))
              rw [Function.update_of_ne hmod_ne]
            · simp [hdiv]
        have hne_v : copyVec c₀ b ≠ copyVec c₀ b1 := fun h => by
          have hb_eq := hcopy_inj c₀ h
          have hk := congrFun hb_eq k₀
          simp [b1, (Finset.mem_filter.mp hb).2] at hk
        have ht_mem : copyVec c₀ b ∈ T j := (hT_spec j).2.2 b (Finset.mem_filter.mp hb).2
        have hsub2 : {copyVec c₀ b, copyVec c₀ b1} ⊆
            ((P.filter fun v => π j v ∈ T j).filter fun v => π j v = copyVec c₀ b) := by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv0_mem, hpi0.symm ▸ ht_mem⟩, hpi0⟩
          · rw [Finset.mem_singleton.mp hv']
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv1_mem, hpi1.symm ▸ ht_mem⟩, hpi1⟩
        have hcard2 : ({copyVec c₀ b, copyVec c₀ b1} : Finset (Fin D → F)).card = 2 :=
          Finset.card_pair hne_v
        exact le_trans (le_of_eq hcard2.symm) (Finset.card_le_card hsub2)
      -- When j.val = 0, the fiber at 0 = copyVec c₀ (fun _ => false) has size ≥ 2 + r (contains 0, e₀, and all P_ext)!
      have hfib_zero : j.val = 0 →
          2 + r ≤ ((P.filter fun v => π j v ∈ T j).filter fun v => π j v = 0).card := by
        intro hj0
        have hc0 : c₀.val = 0 := by dsimp only [c₀]; simp [hj0]
        have hk0 : k₀.val = 0 := by dsimp only [k₀]; simp [hj0]
        let b1 : Fin d → Bool := Function.update (fun _ => false) k₀ true
        have hb1_nz : b1 ∈ nzBits := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by
          have := congrFun h k₀; simp [b1] at this⟩
        have h0_in_T : (0 : Fin D → F) ∈ T j := by
          have hvec0 : copyVec c₀ (fun _ => false) = 0 := by funext i; simp [copyVec]
          rw [← hvec0]; exact (hT_spec j).2.2 (fun _ => false) rfl
        have hpi_ext : ∀ α ∈ A_ext, π j (extVec α) = 0 := fun α _ => by
          funext i; by_cases hij : i = j
          · subst i; exact Function.update_self _ _ _
          · dsimp only [π]; rw [Function.update_of_ne hij]; dsimp only [extVec]
            have hi0 : i.val ≠ 0 := fun h => hij (Fin.ext (by omega))
            simp [hi0]
        have hpi_b1 : π j (copyVec c₀ b1) = 0 := by
          funext i; by_cases hij : i = j
          · subst i; exact Function.update_self _ _ _
          · dsimp only [π]; rw [Function.update_of_ne hij]; dsimp only [copyVec, b1]
            by_cases hdiv : i.val / d = c₀.val
            · simp only [hdiv, ↓reduceIte]
              have hmod_ne : (⟨i.val % d, Nat.mod_lt _ (by omega)⟩ : Fin d) ≠ k₀ := fun h => hij (Fin.ext (by
                have h1 : i.val % d = j.val % d := congrArg Fin.val h
                have h2 : i.val / d = j.val / d := hdiv
                rw [← Nat.div_add_mod i.val d, ← Nat.div_add_mod j.val d, h1, h2]))
              simp [hmod_ne]
            · simp [hdiv]
        have hne_0_b1 : (0 : Fin D → F) ≠ copyVec c₀ b1 := fun h =>
          Finset.disjoint_left.mp hdisj_0_cubes (Finset.mem_singleton_self 0)
            (Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ _, Finset.mem_image.mpr ⟨b1, hb1_nz, h.symm⟩⟩)
        have hpair_disj : Disjoint ({0, copyVec c₀ b1} : Finset (Fin D → F)) P_ext := by
          refine Disjoint.mono_left ?_ hdisj_0c_ext
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
          · rw [Finset.mem_singleton.mp hv']
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ _, Finset.mem_image_of_mem _ hb1_nz⟩)
        have hsub_all : ({0, copyVec c₀ b1} ∪ P_ext) ⊆
            ((P.filter fun v => π j v ∈ T j).filter fun v => π j v = 0) := by
          intro v hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · rcases Finset.mem_insert.mp hv1 with rfl | hv'
            · have hpi0 : π j 0 = 0 := by funext i; by_cases hij : i = j <;> simp [π, hij]
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0)), hpi0.symm ▸ h0_in_T⟩, hpi0⟩
            · rw [Finset.mem_singleton.mp hv']
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ _, Finset.mem_image_of_mem _ hb1_nz⟩)), hpi_b1.symm ▸ h0_in_T⟩, hpi_b1⟩
          · rcases Finset.mem_image.mp hv2 with ⟨α, hα, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hv2, (hpi_ext α hα).symm ▸ h0_in_T⟩, hpi_ext α hα⟩
        have hcard_all : ({0, copyVec c₀ b1} ∪ P_ext : Finset (Fin D → F)).card = 2 + r := by
          rw [Finset.card_union_of_disjoint hpair_disj, Finset.card_pair hne_0_b1, hP_ext_card]
        exact le_trans (le_of_eq hcard_all.symm) (Finset.card_le_card hsub_all)
      -- Split ∑ t ∈ T j into Core and T j \ Core
      have hCore_card : Core.card = 2 ^ (d - 1) := by
        rw [Finset.card_image_of_injective _ (hcopy_inj c₀)]
        let e : {b : Fin d → Bool // b k₀ = false} ≃ ((Finset.univ \ {k₀} : Finset (Fin d)) → Bool) :=
          { toFun := fun b i => b.val i.val
            invFun := fun f => ⟨fun i => if hi : i = k₀ then false else f ⟨i, by simp [hi]⟩, by simp⟩
            left_inv := fun b => by
              apply Subtype.ext; funext i; by_cases hi : i = k₀
              · subst hi; simp [b.property]
              · simp [hi]
            right_inv := fun f => by
              funext ⟨i, hi⟩
              have hne : i ≠ k₀ := by simp at hi; exact hi
              dsimp only; simp [hne] }
        have hcard_coe : Fintype.card {b : Fin d → Bool // b k₀ = false} = B₀.card := by
          rw [Fintype.card_subtype]
        rw [← hcard_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_singleton]
      rw [← Finset.sum_sdiff hCore_sub_T]
      have hsum_rest : (T j \ Core).card ≤
          ∑ t ∈ T j \ Core, ((P.filter fun v => π j v ∈ T j).filter fun v => π j v = t).card := by
        calc (T j \ Core).card = ∑ _t ∈ T j \ Core, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun t ht => hfib_pos t (Finset.mem_sdiff.mp ht).1
      have hsum_core : 2 * Core.card + (if j.val = 0 then r else 0) ≤
          ∑ t ∈ Core, ((P.filter fun v => π j v ∈ T j).filter fun v => π j v = t).card := by
        by_cases hj0 : j.val = 0
        · rw [ite_eq_left hj0]
          have h0_in_Core : (0 : Fin D → F) ∈ Core := by
            have hvec0 : copyVec c₀ (fun _ => false) = 0 := by funext i; simp [copyVec]
            exact Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hvec0⟩
          rw [← Finset.add_sum_erase _ _ h0_in_Core]
          have herase : 2 * (Core.card - 1) ≤
              ∑ t ∈ Core.erase 0, ((P.filter fun v => π j v ∈ T j).filter fun v => π j v = t).card := by
            calc 2 * (Core.card - 1) = ∑ _t ∈ Core.erase 0, 2 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem h0_in_Core, smul_eq_mul, mul_comm]
              _ ≤ _ := Finset.sum_le_sum fun t ht => by
                  rcases Finset.mem_image.mp (Finset.mem_erase.mp ht).2 with ⟨b, hb, rfl⟩
                  exact hfib_core b hb
          have h0_lb := hfib_zero hj0
          have hCore_pos : 1 ≤ Core.card := Finset.card_pos.mpr ⟨0, h0_in_Core⟩
          omega
        · rw [ite_eq_right hj0, add_zero]
          calc 2 * Core.card = ∑ _t ∈ Core, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun t ht => by
                rcases Finset.mem_image.mp ht with ⟨b, hb, rfl⟩
                exact hfib_core b hb
      have hcard_sdiff : (T j \ Core).card = ℓ - 2 ^ (d - 1) := by
        rw [Finset.card_sdiff_of_subset hCore_sub_T, (hT_spec j).2.1, hCore_card]
      omega
    calc
      D * ℓ + (p * d * 2 ^ (d - 1) + r)
          = ∑ j : Fin D, (ℓ + 2 ^ (d - 1) + (if j.val = 0 then r else 0)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
            have hite : (∑ j : Fin D, if j.val = 0 then r else 0) = r := by
              rw [Finset.sum_eq_single ⟨0, hD_pos⟩]
              · simp
              · intro j _ hne; have : j.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hite]; dsimp only [D]; ring
      _ ≤ ∑ j : Fin D, (P.filter fun v => π j v ∈ T j).card := Finset.sum_le_sum fun j _ => hj_lb j
  -- Every point v ∈ P has 0 ≤ hcnt v ≤ D, and total hits ≤ M * D!
  let hcnt (v : Fin D → F) : ℕ := (Finset.univ.filter fun j : Fin D => π j v ∈ T j).card
  have hcnt_le_D : ∀ v ∈ P, hcnt v ≤ D := fun v _ => by
    calc hcnt v ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = D := by simp
  have htot_eq : ∑ v ∈ P, hcnt v = ∑ j : Fin D, (P.filter fun v => π j v ∈ T j).card := by
    simp only [hcnt, Finset.card_filter]
    exact Finset.sum_comm
  have hmax_le : ∑ v ∈ P, hcnt v ≤ M * D := by
    calc ∑ v ∈ P, hcnt v ≤ ∑ _v ∈ P, D := Finset.sum_le_sum hcnt_le_D
      _ = M * D := by rw [Finset.sum_const, hP_card, smul_eq_mul]
  have hmax_G : D * ℓ + (p * d * 2 ^ (d - 1) + r) ≤ M * D := le_trans hsum_ge (htot_eq ▸ hmax_le)
  let cfg : CoordConfig F D ℓ M := {
    P := P
    hP_card := hP_card
    chosen := T
    hchosen_card := fun j => le_of_eq (hT_spec j).2.1
  }
  have hcfg_tot : cfg.totalCovered = ∑ v ∈ P, hcnt v := rfl
  exact ⟨hmax_G, ⟨cfg, by rw [hcfg_tot, htot_eq]; exact hsum_ge⟩⟩

private lemma initial_slope_lb_le_GM (d M p r G : ℕ) (hd2 : 2 ≤ d) (hp_pos : 1 ≤ p)
    (hM_eq : M - 1 = p * (2 ^ d - 1) + r) (hr_lt : r < 2 ^ d - 1)
    (hG_ge_nat : p * d * 2 ^ (d - 1) ≤ G) (hM_pos : (0 : ℝ) < (M : ℝ)) :
    ((d : ℝ) * (2 ^ (d - 1) : ℝ) / ((2 ^ d : ℝ) - 1)) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ)) ≤
      (G : ℝ) / (M : ℝ) := by
  have h2d_ge4 : 4 ≤ 2 ^ d := by
    have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd2
    norm_num at this; exact this
  have h2d1_pos : (0 : ℝ) < (2 ^ d : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (2 ^ d : ℝ) := by exact_mod_cast h2d_ge4
    linarith
  have hr_le : r ≤ 2 ^ d - 2 := by omega
  have hp_mul : M - (2 ^ d - 1) ≤ p * (2 ^ d - 1) := by omega
  have hp_r : ((M : ℝ) - ((2 ^ d : ℝ) - 1)) / ((2 ^ d : ℝ) - 1) ≤ (p : ℝ) := by
    rw [div_le_iff₀ h2d1_pos]
    have h1 : (M : ℝ) - ((2 ^ d : ℝ) - 1) = ((M - (2 ^ d - 1) : ℕ) : ℝ) := by
      have hle : 2 ^ d - 1 ≤ M := by
        have : 2 ^ d - 1 ≤ p * (2 ^ d - 1) := Nat.le_mul_of_pos_left _ hp_pos
        omega
      rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ 2 ^ d), Nat.cast_one, Nat.cast_pow]
      norm_num
    have h2 : ((M - (2 ^ d - 1) : ℕ) : ℝ) ≤ (p : ℝ) * ((2 ^ d : ℝ) - 1) := by
      have : ((M - (2 ^ d - 1) : ℕ) : ℝ) ≤ ((p * (2 ^ d - 1) : ℕ) : ℝ) := by exact_mod_cast hp_mul
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ d), Nat.cast_one, Nat.cast_pow] at this
      norm_num at this
      exact this
    linarith
  have hG_ge : (p : ℝ) * (d : ℝ) * (2 ^ (d - 1) : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG_ge_nat
  have h1 : ((M : ℝ) - ((2 ^ d : ℝ) - 1)) / ((2 ^ d : ℝ) - 1) * ((d : ℝ) * (2 ^ (d - 1) : ℝ)) ≤ (G : ℝ) := by
    have hnn : (0 : ℝ) ≤ (d : ℝ) * (2 ^ (d - 1) : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right hp_r hnn
    linarith [show (p : ℝ) * ((d : ℝ) * (2 ^ (d - 1) : ℝ)) = (p : ℝ) * (d : ℝ) * (2 ^ (d - 1) : ℝ) by ring]
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hsub : 1 - ((2 ^ d : ℝ) - 1) / (M : ℝ) = ((M : ℝ) - ((2 ^ d : ℝ) - 1)) / (M : ℝ) := by
    symm; rw [sub_div, div_self hMne]
  have h2 : ((d : ℝ) * (2 ^ (d - 1) : ℝ) / ((2 ^ d : ℝ) - 1)) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ)) =
      ((M : ℝ) - ((2 ^ d : ℝ) - 1)) / ((2 ^ d : ℝ) - 1) * ((d : ℝ) * (2 ^ (d - 1) : ℝ)) / (M : ℝ) := by
    rw [hsub]; ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 (le_of_lt hM_pos)

/-- **Theorem 7 (`thm:initial-slope`), Part 1 (Universal `Θ(log ℓ)` Initial-Slope Bounds, eq. (23))**:
For all `ℓ, a ≥ 2` (`M = ℓ^a`, `d = ⌊log₂ ℓ⌋ + 1 = A_log ℓ`),
`d * 2^(d-1) / (2^d - 1) * (1 - (2^d - 1) / M) ≤ μ_inf*(ℓ, a) ≤ μ_sup*(ℓ, a) ≤ d - β_{ℓ,M} / M < d`. -/
theorem theorem_initial_slope_bounds (ℓ a : ℕ) (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a) :
    let d := A_log ℓ
    let M := ℓ ^ a
    ((d : ℝ) * (2 ^ (d - 1) : ℝ) / ((2 ^ d : ℝ) - 1)) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ)) ≤ muInf ℓ a ∧
    muInf ℓ a ≤ muSup ℓ a ∧
    muSup ℓ a ≤ (d : ℝ) - (beta_log ℓ M : ℝ) / (M : ℝ) ∧
    (d : ℝ) - (beta_log ℓ M : ℝ) / (M : ℝ) < (d : ℝ) := by
  intro d M
  have hM_ge4 : 4 ≤ M := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ ℓ ^ 2 := Nat.pow_le_pow_left hℓ 2
      _ ≤ ℓ ^ a := Nat.pow_le_pow_right (by omega) ha
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hd2 : 2 ≤ d := by
    unfold d A_log
    have : 1 ≤ Nat.log 2 ℓ := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
    omega
  have h2d_ge4 : 4 ≤ 2 ^ d := by
    have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd2
    norm_num at this; exact this
  have h2d1_pos : (0 : ℝ) < (2 ^ d : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (2 ^ d : ℝ) := by exact_mod_cast h2d_ge4
    linarith
  have hℓM : ℓ < M := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ < ℓ ^ a := Nat.pow_lt_pow_right (by omega) (by omega)
  -- Upper bound on slopeQuot ℓ a R for ALL R > 0 from Theorem 2(3)
  let ub : ℝ := (d : ℝ) - (beta_log ℓ M : ℝ) / (M : ℝ)
  have hub_ev : ∀ R : ℝ, 0 < R → slopeQuot ℓ a R ≤ ub := by
    intro R hR0
    obtain ⟨h1, h2⟩ := theorem_delta_bl_frs_achievability ℓ a hℓ ha R hR0
    have hle : 1 - (ℓ : ℝ) / (M : ℝ) - ub * R ≤ rhoStar R ℓ a := le_trans h1 h2
    unfold slopeQuot
    rw [div_le_iff₀ hR0]
    dsimp only [M] at hle ⊢
    linarith
  -- Lower bound on slopeQuot ℓ a R for all 0 < R < R₀ from hypercube-star CoordConfig + Lemma 3!
  let p := (M - 1) / (2 ^ d - 1)
  let r := (M - 1) % (2 ^ d - 1)
  let D := d * p
  let G := p * d * 2 ^ (d - 1) + r
  have hp_pos : 1 ≤ p := by
    have h1 : 2 ^ d - 1 ≤ M - 1 := by
      have h2d_hi : ℓ < 2 ^ d := by unfold d A_log; exact Nat.lt_pow_succ_log_self (by norm_num) ℓ
      have h2d_le : 2 ^ d ≤ 2 * ℓ := by
        have hlo : 2 ^ (d - 1) ≤ ℓ := by
          have : d - 1 = Nat.log 2 ℓ := by unfold d A_log; omega
          rw [this]; exact Nat.pow_log_le_self 2 (by omega)
        have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
        omega
      have h1' : ℓ ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) ha
      have hsq : 2 * ℓ ≤ ℓ ^ 2 := by nlinarith
      omega
    dsimp only [p]; exact Nat.div_pos h1 (by omega)
  have hD_pos : 1 ≤ D := Nat.mul_pos (by omega) hp_pos
  -- Pick a prime q > 2^d to obtain hmax_le : D * ℓ + G ≤ M * D!
  obtain ⟨q₀, hq₀_ge, hq₀_prime⟩ := Nat.exists_infinite_primes (2 ^ d + 1)
  have : Fact q₀.Prime := ⟨hq₀_prime⟩
  obtain ⟨hmax_le, _⟩ :=
    exists_hypercube_star_coordConfig ℓ a hℓ ha (ZMod q₀) (by rw [ZMod.card]; have hq' : 2 ^ A_log ℓ + 1 ≤ q₀ := hq₀_ge; omega)
  have hmax_le' : D * ℓ + G ≤ M * D := hmax_le
  have hmin_le : M * 0 ≤ D * ℓ + G := by simp
  obtain ⟨hden1_pos, hden2_pos⟩ :=
    lemma_coord_converse_denominators_pos hD_pos (by omega : 1 ≤ ℓ) hℓM hmax_le hmin_le
  let R₀ : ℝ := min ((ℓ : ℝ) / ((M : ℝ) * (D : ℝ) - (G : ℝ)))
    (((M - ℓ : ℕ) : ℝ) / (2 * (M : ℝ) * (D : ℝ)))
  have hR₀_pos : 0 < R₀ := by
    dsimp only [R₀]
    refine lt_min (div_pos (by positivity) hden1_pos) (div_pos ?_ (by positivity))
    have : 1 ≤ M - ℓ := by omega
    exact_mod_cast this
  have hG_lb_R : ∀ R : ℝ, 0 < R → R < R₀ → (G : ℝ) / (M : ℝ) ≤ slopeQuot ℓ a R := by
    intro R hR0 hR_lt
    have hR1_base : R < (ℓ : ℝ) / ((M : ℝ) * (D : ℝ) - (G : ℝ)) := lt_of_lt_of_le hR_lt (min_le_left _ _)
    have hR2_base : R < ((M - ℓ : ℕ) : ℝ) / (2 * (M : ℝ) * (D : ℝ)) :=
      lt_of_lt_of_le hR_lt (min_le_right _ _)
    -- Prove rhoStar R ℓ a ≤ 1 - (ℓ + G * R) / M using lemma_coord_converse_finite at s ≥ max D (2^d + 1)
    have hrho_le : rhoStar R ℓ a ≤ 1 - ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) := by
      have hnonneg : 0 ≤ 1 - ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) := by
        have hG_le : (G : ℝ) ≤ (M : ℝ) * (D : ℝ) - (D : ℝ) * (ℓ : ℝ) := by
          have : ((D * ℓ + G : ℕ) : ℝ) ≤ ((M * D : ℕ) : ℝ) := by exact_mod_cast hmax_le
          push_cast at this; linarith
        have hR_lt_invD : R < 1 / (D : ℝ) := by
          have h1 : (D : ℝ) * (ℓ : ℝ) ≤ (M : ℝ) * (D : ℝ) - (G : ℝ) := by linarith
          have hD_r : (0 : ℝ) < (D : ℝ) := by positivity
          have : (ℓ : ℝ) / ((M : ℝ) * (D : ℝ) - (G : ℝ)) ≤ 1 / (D : ℝ) := by
            rw [div_le_div_iff₀ hden1_pos hD_r]; linarith
          linarith
        have hGR : (G : ℝ) * R ≤ (M : ℝ) - (ℓ : ℝ) := by
          have hD_r : (0 : ℝ) < (D : ℝ) := by positivity
          have h1 : (G : ℝ) * R ≤ (G : ℝ) * (1 / (D : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hR_lt_invD) (Nat.cast_nonneg G)
          have h2 : (G : ℝ) * (1 / (D : ℝ)) ≤ ((M : ℝ) * (D : ℝ) - (D : ℝ) * (ℓ : ℝ)) * (1 / (D : ℝ)) :=
            mul_le_mul_of_nonneg_right hG_le (by positivity)
          have h3 : ((M : ℝ) * (D : ℝ) - (D : ℝ) * (ℓ : ℝ)) * (1 / (D : ℝ)) = (M : ℝ) - (ℓ : ℝ) := by
            field_simp
          linarith
        have : ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
        linarith
      apply rhoStar_le_of_not_achievable hnonneg
      intro ρ hρ_gt _ hAch
      rcases hAch with ⟨_, _, s₀, hs₀⟩
      let s := max (max s₀ D) (2 ^ d + 1)
      have hs_s₀ : s ≥ s₀ := le_trans (le_max_left _ _) (le_max_left _ _)
      have hs_D : D ≤ s := le_trans (le_max_right _ _) (le_max_left _ _)
      have hs_2d : 2 ^ d + 1 ≤ s := le_max_right _ _
      -- For every G' ∈ [G, M*D - D*ℓ], lemma_coord_converse_finite gives a threshold n₀(G')
      have hex_n0 : ∀ G' ∈ Finset.Icc G (M * D - D * ℓ),
          ∃ n₀ : ℕ, ∀ n ≥ n₀,
            ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (γ : F) (α : Fin n → F),
              ValidFRS F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α →
              ∀ cfg : CoordConfig F D ℓ M,
                cfg.totalCovered = D * ℓ + G' →
                (∀ p ∈ cfg.P, 0 ≤ cfg.hitAxes p ∧ cfg.hitAxes p ≤ D) →
                ¬ IsFRSListRecoverable F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α
                    (1 - ((ℓ : ℝ) + (G' : ℝ) * R) / (M : ℝ) + (1 + 3 * (G' : ℝ) / (M : ℝ)) / (n : ℝ))
                    ℓ (M - 1) := by
        intro G' hG'
        have hG'_lo : G ≤ G' := (Finset.mem_Icc.mp hG').1
        have hG'_hi : G' ≤ M * D - D * ℓ := (Finset.mem_Icc.mp hG').2
        have hmax' : D * ℓ + G' ≤ M * D := by omega
        have hmin' : M * 0 ≤ D * ℓ + G' := by simp
        obtain ⟨hden1', hden2'⟩ :=
          lemma_coord_converse_denominators_pos hD_pos (by omega : 1 ≤ ℓ) hℓM hmax' hmin'
        have hR1' : R < (ℓ : ℝ) / ((M : ℝ) * (D : ℝ) - (G' : ℝ)) := by
          refine lt_of_lt_of_le hR1_base ?_
          apply div_le_div_of_nonneg_left (by positivity) hden1'
          have : (G : ℝ) ≤ (G' : ℝ) := by exact_mod_cast hG'_lo
          linarith
        have hR2' : R < ((M - ℓ : ℕ) : ℝ) / ((M : ℝ) * (D : ℝ) + (G' : ℝ) - (M : ℝ) * (0 : ℕ)) := by
          refine lt_of_lt_of_le hR2_base ?_
          apply div_le_div_of_nonneg_left (by positivity) hden2'
          have hG'le : (G' : ℝ) ≤ (M : ℝ) * (D : ℝ) := by
            have : G' ≤ M * D := by omega
            exact_mod_cast this
          simp only [Nat.cast_zero, mul_zero, sub_zero]
          linarith
        exact lemma_coord_converse_finite D ℓ M G' D 0 hD_pos (by omega) hℓM
          hmax' hmin' R hR0 hR1' hR2' s hs_D
      choose n0_fn hn0_fn using hex_n0
      let n₀ : ℕ := (Finset.Icc G (M * D - D * ℓ)).attach.sup fun x => n0_fn x.1 x.2
      obtain ⟨n₁, hn₁⟩ := hs₀ s hs_s₀
      let C : ℝ := 1 + 3 * ((M * D : ℕ) : ℝ) / (M : ℝ)
      let gap : ℝ := ρ - (1 - ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ))
      have hgap : 0 < gap := by dsimp only [gap]; linarith
      obtain ⟨N_gap, hN_gap⟩ := exists_nat_gt (C / gap)
      obtain ⟨N_k, hN_k⟩ := exists_nat_gt ((1 : ℝ) / (R * (s : ℝ)))
      let n := max (max n₀ n₁) (max (N_gap + 1) (N_k + 1))
      have hn_pos : 1 ≤ n := by omega
      have hk_pos : 1 ≤ ⌊R * (s : ℝ) * (n : ℝ)⌋₊ := by
        rw [Nat.one_le_floor_iff]
        have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
        have h1 : (1 : ℝ) / (R * (s : ℝ)) < (n : ℝ) := by
          have : (N_k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N_k < n)
          linarith
        have h2 := (div_lt_iff₀ (mul_pos hR0 hs_pos)).mp h1
        linarith [show (n : ℝ) * (R * (s : ℝ)) = R * (s : ℝ) * (n : ℝ) by ring]
      have hk_le : ⌊R * (s : ℝ) * (n : ℝ)⌋₊ ≤ s * n := by
        have hR_lt1 : R < 1 := by
          have h1 : (ℓ : ℝ) ≤ (M : ℝ) * (D : ℝ) - (G : ℝ) := by
            have hD1 : ℓ ≤ D * ℓ := Nat.le_mul_of_pos_left ℓ hD_pos
            have hcast : (D : ℝ) * (ℓ : ℝ) + (G : ℝ) ≤ (M : ℝ) * (D : ℝ) := by exact_mod_cast hmax_le
            have hcast2 : (ℓ : ℝ) ≤ (D : ℝ) * (ℓ : ℝ) := by exact_mod_cast hD1
            linarith
          have : (ℓ : ℝ) / ((M : ℝ) * (D : ℝ) - (G : ℝ)) ≤ 1 :=
            (div_le_one hden1_pos).mpr h1
          linarith
        have hsn : R * (s : ℝ) * (n : ℝ) ≤ ((s * n : ℕ) : ℝ) := by
          rw [Nat.cast_mul]; nlinarith [show (0 : ℝ) ≤ (s : ℝ) * (n : ℝ) by positivity]
        exact Nat.floor_le_of_le hsn
      obtain ⟨p_prime, hp_fact, γ, α, hp_gt, hV⟩ :=
        exists_validFRS_prime s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ (by omega) hn_pos hk_pos hk_le
      have hF_gt : 2 ^ d < Fintype.card (ZMod p_prime) := by
        rw [ZMod.card]; have : s ≤ s * n := Nat.le_mul_of_pos_right s hn_pos; omega
      obtain ⟨_, cfg, hcfg_ge⟩ :=
        exists_hypercube_star_coordConfig ℓ a hℓ ha (ZMod p_prime) hF_gt
      have hhit_le_D : ∀ p ∈ cfg.P, 0 ≤ cfg.hitAxes p ∧ cfg.hitAxes p ≤ D := fun p _ =>
        ⟨Nat.zero_le _, by
          calc cfg.hitAxes p ≤ (Finset.univ : Finset (Fin D)).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = D := by simp⟩
      have htot_le_MD : cfg.totalCovered ≤ M * D := by
        calc cfg.totalCovered = ∑ p ∈ cfg.P, cfg.hitAxes p := rfl
          _ ≤ ∑ _p ∈ cfg.P, D := Finset.sum_le_sum fun p hp => (hhit_le_D p hp).2
          _ = M * D := by rw [Finset.sum_const, cfg.hP_card, smul_eq_mul]
      have hcfg_ge' : D * ℓ + G ≤ cfg.totalCovered := hcfg_ge
      let G' : ℕ := cfg.totalCovered - D * ℓ
      have hG'_mem : G' ∈ Finset.Icc G (M * D - D * ℓ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have htot_eq' : cfg.totalCovered = D * ℓ + G' := by omega
      have hn_ge_n0' : n0_fn G' hG'_mem ≤ n := by
        have hle_sup : n0_fn G' hG'_mem ≤ n₀ :=
          Finset.le_sup (f := fun x : {x // x ∈ Finset.Icc G (M * D - D * ℓ)} => n0_fn x.1 x.2)
            (Finset.mem_attach _ ⟨G', hG'_mem⟩)
        omega
      have hLR := hn₁ n (by omega) (ZMod p_prime) γ α hV
      have hnotLR := hn0_fn G' hG'_mem n hn_ge_n0' (ZMod p_prime) γ α hV cfg htot_eq' hhit_le_D
      apply hnotLR
      -- Monotonicity: ρ' := 1 - (ℓ + G' * R) / M + (1 + 3 * G' / M) / n ≤ 1 - (ℓ + G * R) / M + C / n < ρ
      have hC_lt : C / (n : ℝ) < gap := by
        have h1 : C / gap < (n : ℝ) := by
          have : (N_gap : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N_gap < n)
          linarith
        have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
        rw [div_lt_iff₀ hn_r]
        have h2 := (div_lt_iff₀ hgap).mp h1
        linarith
      have hG'_ge_G_r : (G : ℝ) ≤ (G' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hG'_mem).1
      have hG'_le_MD_r : (G' : ℝ) ≤ ((M * D : ℕ) : ℝ) := by exact_mod_cast (by omega : G' ≤ M * D)
      have hrho'_le : 1 - ((ℓ : ℝ) + (G' : ℝ) * R) / (M : ℝ) + (1 + 3 * (G' : ℝ) / (M : ℝ)) / (n : ℝ) ≤ ρ := by
        have h1 : ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) ≤ ((ℓ : ℝ) + (G' : ℝ) * R) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hM_pos)
        have h2 : (1 + 3 * (G' : ℝ) / (M : ℝ)) / (n : ℝ) ≤ C / (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
          dsimp only [C]
          have : 3 * (G' : ℝ) / (M : ℝ) ≤ 3 * ((M * D : ℕ) : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos)
          linarith
        dsimp only [gap] at hC_lt
        linarith
      intro Slist hSlist Mset hMdeg hMmiss
      exact hLR Slist hSlist Mset hMdeg fun f hf =>
        le_trans (hMmiss f hf) (mul_le_mul_of_nonneg_right hrho'_le (Nat.cast_nonneg n))
    unfold slopeQuot
    rw [le_div_iff₀ hR0]
    have heq : 1 - (ℓ : ℝ) / (M : ℝ) - (1 - ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ)) = (G : ℝ) / (M : ℝ) * R := by ring
    dsimp only [M] at hrho_le ⊢
    linarith
  -- Compare G / M with the theorem's lower bound
  let lb : ℝ := ((d : ℝ) * (2 ^ (d - 1) : ℝ) / ((2 ^ d : ℝ) - 1)) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ))
  have hlb_le_GM : lb ≤ (G : ℝ) / (M : ℝ) :=
    initial_slope_lb_le_GM d M p r G hd2 hp_pos
      (by dsimp only [p, r]; rw [Nat.mul_comm, Nat.div_add_mod])
      (Nat.mod_lt _ (by omega))
      (Nat.le_add_right _ _)
      hM_pos
  -- Now deduce liminf / limsup inequalities on 𝓝[>] 0!
  have hIoo_mem : Set.Ioo (0 : ℝ) R₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hR₀_pos
  have hev_lb : ∀ᶠ R in 𝓝[>] (0 : ℝ), lb ≤ slopeQuot ℓ a R :=
    Filter.mem_of_superset hIoo_mem fun R hR => le_trans hlb_le_GM (hG_lb_R R hR.1 hR.2)
  have hev_ub : ∀ᶠ R in 𝓝[>] (0 : ℝ), slopeQuot ℓ a R ≤ ub :=
    Filter.mem_of_superset hIoo_mem fun R hR => hub_ev R hR.1
  have hub_lt_d : ub < (d : ℝ) := by
    dsimp only [ub]
    have hbeta_pos : (0 : ℝ) < (beta_log ℓ M : ℝ) := by
      have h1 : A_log ℓ ≤ beta_log ℓ M := by unfold beta_log; exact Nat.le_add_right _ _
      have h2 : 1 ≤ beta_log ℓ M := by have : 2 ≤ A_log ℓ := hd2; omega
      exact_mod_cast h2
    have : 0 < (beta_log ℓ M : ℝ) / (M : ℝ) := div_pos hbeta_pos hM_pos
    linarith
  have hlim_bounds : ∀ (f : ℝ → ℝ) (L U : ℝ),
      (∀ᶠ R in 𝓝[>] (0 : ℝ), L ≤ f R) → (∀ᶠ R in 𝓝[>] (0 : ℝ), f R ≤ U) →
      L ≤ liminf f (𝓝[>] (0 : ℝ)) ∧
      liminf f (𝓝[>] (0 : ℝ)) ≤ limsup f (𝓝[>] (0 : ℝ)) ∧
      limsup f (𝓝[>] (0 : ℝ)) ≤ U := fun f L U hL hU => by
    have hba : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) f := ⟨U, hU⟩
    have hbb : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) f := ⟨L, hL⟩
    exact ⟨le_liminf_of_le hba.isCoboundedUnder_ge hL,
      liminf_le_limsup hba hbb,
      limsup_le_of_le hbb.isCoboundedUnder_le hU⟩
  obtain ⟨hlb_liminf, hliminf_le_limsup, hlimsup_ub⟩ := hlim_bounds (slopeQuot ℓ a) lb ub hev_lb hev_ub
  exact ⟨hlb_liminf, hliminf_le_limsup, hlimsup_ub, hub_lt_d⟩

/-- **Theorem 7 (`thm:initial-slope`), Part 2 (Factor-of-2 Iff Criterion)**:
The ratio of the relaxed upper bound `d` to the lower bound `(d * 2^(d-1) / (2^d - 1)) * (1 - (2^d - 1) / ℓ^a)`
is at most `2` if and only if `ℓ^a ≥ 2^d * (2^d - 1)`. This holds for all `a ≥ 4, ℓ ≥ 2` and all
`a = 3, ℓ ≥ 3`, and fails for `a = 2`. -/
theorem theorem_initial_slope_ratio_iff (ℓ a : ℕ) (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a) :
    let d := A_log ℓ
    let M := ℓ ^ a
    let lb := ((d : ℝ) * (2 ^ (d - 1) : ℝ) / ((2 ^ d : ℝ) - 1)) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ))
    ((d : ℝ) / lb ≤ 2 ↔ 2 ^ d * (2 ^ d - 1) ≤ M) ∧
    (4 ≤ a → 2 ^ d * (2 ^ d - 1) ≤ M) ∧
    (a = 3 → 3 ≤ ℓ → 2 ^ d * (2 ^ d - 1) ≤ M) ∧
    (a = 2 → ¬ (2 ^ d * (2 ^ d - 1) ≤ M)) := by
  intro d M lb
  have hd2 : 2 ≤ d := by
    unfold d A_log
    have : 1 ≤ Nat.log 2 ℓ := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
    omega
  have h2d_lo : 2 ^ (d - 1) ≤ ℓ := by
    have : d - 1 = Nat.log 2 ℓ := by unfold d A_log; omega
    rw [this]; exact Nat.pow_log_le_self 2 (by omega)
  have h2d_hi : ℓ < 2 ^ d := by
    unfold d A_log; exact Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have h2d_ge4 : 4 ≤ 2 ^ d := by
    have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd2
    norm_num at this; exact this
  have h2d_eq : (2 ^ d : ℝ) = 2 * (2 ^ (d - 1) : ℝ) := by
    cases hd_eq : d with
    | zero => omega
    | succ d' => simp [pow_succ, mul_comm]
  have hM_gt : 2 ^ d - 1 < M := by
    have h1 : ℓ ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) ha
    have h2d_le : 2 ^ d ≤ 2 * ℓ := by
      have : 2 ^ d = 2 * 2 ^ (d - 1) := by
        cases hd_eq : d with
        | zero => omega
        | succ d' => simp [pow_succ, mul_comm]
      omega
    have hsq : 2 * ℓ ≤ ℓ ^ 2 := by nlinarith
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h2d1_pos : (0 : ℝ) < (2 ^ d : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (2 ^ d : ℝ) := by exact_mod_cast h2d_ge4
    linarith
  have hlb_pos : 0 < lb := by
    dsimp only [lb]
    apply mul_pos (div_pos (by positivity) h2d1_pos)
    have hlt : (2 ^ d : ℝ) - 1 < (M : ℝ) := by
      have : ((2 ^ d - 1 : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hM_gt
      rwa [Nat.cast_sub (by omega : 1 ≤ 2 ^ d), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at this
    have : ((2 ^ d : ℝ) - 1) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr hlt
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- d / lb ≤ 2 ↔ 2^d * (2^d - 1) ≤ M
    rw [div_le_iff₀ hlb_pos]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    -- d ≤ 2 * lb ↔ 1 ≤ 2 * (2^(d-1) / (2^d - 1)) * (1 - (2^d - 1) / M)
    --   ↔ (2^d - 1) ≤ 2^d * (1 - (2^d - 1) / M) ↔ 2^d * (2^d - 1) / M ≤ 1 ↔ 2^d * (2^d - 1) ≤ M
    have hrew : 2 * lb = (d : ℝ) * ((2 ^ d : ℝ) / ((2 ^ d : ℝ) - 1)) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ)) := by
      dsimp only [lb]; rw [h2d_eq]; ring
    rw [hrew]
    constructor
    · intro h
      have h1 : 1 ≤ ((2 ^ d : ℝ) / ((2 ^ d : ℝ) - 1)) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ)) := by
        nlinarith
      have h2 : (2 ^ d : ℝ) - 1 ≤ (2 ^ d : ℝ) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt h2d1_pos)
        have hcancel : ((2 ^ d : ℝ) - 1) * ((2 ^ d : ℝ) / ((2 ^ d : ℝ) - 1) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ))) =
            (2 ^ d : ℝ) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ)) := by field_simp
        linarith
      have h3 : (2 ^ d : ℝ) * ((2 ^ d : ℝ) - 1) ≤ (M : ℝ) := by
        have := mul_le_mul_of_nonneg_right h2 (le_of_lt hM_pos)
        have hcancel : (2 ^ d : ℝ) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ)) * (M : ℝ) =
            (2 ^ d : ℝ) * (M : ℝ) - (2 ^ d : ℝ) * ((2 ^ d : ℝ) - 1) := by field_simp
        linarith
      have hcast : ((2 ^ d * (2 ^ d - 1) : ℕ) : ℝ) ≤ (M : ℝ) := by
        rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ d), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      exact_mod_cast hcast
    · intro h
      have h3 : (2 ^ d : ℝ) * ((2 ^ d : ℝ) - 1) ≤ (M : ℝ) := by
        have hcast : ((2 ^ d * (2 ^ d - 1) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h
        rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ d), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hcast
      have h2 : (2 ^ d : ℝ) - 1 ≤ (2 ^ d : ℝ) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ)) := by
        have : ((2 ^ d : ℝ) * ((2 ^ d : ℝ) - 1)) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr h3
        have heq : (2 ^ d : ℝ) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ)) =
            (2 ^ d : ℝ) - ((2 ^ d : ℝ) * ((2 ^ d : ℝ) - 1)) / (M : ℝ) := by ring
        linarith
      have h1 : 1 ≤ ((2 ^ d : ℝ) / ((2 ^ d : ℝ) - 1)) * (1 - ((2 ^ d : ℝ) - 1) / (M : ℝ)) := by
        rw [div_mul_eq_mul_div, one_le_div h2d1_pos]
        exact h2
      nlinarith
  · -- a ≥ 4: ℓ^a ≥ 2^(4(d-1)) ≥ 2^(2d) > 2^d * (2^d - 1)
    intro ha4
    have h1 : 2 ^ (4 * (d - 1)) ≤ M := by
      calc 2 ^ (4 * (d - 1)) = (2 ^ (d - 1)) ^ 4 := by rw [pow_mul']
        _ ≤ ℓ ^ 4 := Nat.pow_le_pow_left h2d_lo 4
        _ ≤ ℓ ^ a := Nat.pow_le_pow_right (by omega) ha4
    have h2 : 2 ^ (2 * d) ≤ 2 ^ (4 * (d - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ d * (2 ^ d - 1) ≤ 2 ^ (2 * d) := by
      have : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [two_mul, pow_add]
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact le_trans h3 (le_trans h2 h1)
  · -- a = 3, ℓ ≥ 3
    intro ha3 hℓ3
    subst ha3
    by_cases hℓ3' : ℓ = 3
    · subst hℓ3'
      have hd_eq : d = 2 := by unfold d A_log; decide
      dsimp only [M]; rw [hd_eq]; norm_num
    · have hℓ4 : 4 ≤ ℓ := by omega
      have hd3 : 3 ≤ d := by
        unfold d A_log
        have : 2 ≤ Nat.log 2 ℓ := by
          rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
        omega
      have h1 : 2 ^ (3 * (d - 1)) ≤ ℓ ^ 3 := by
        calc 2 ^ (3 * (d - 1)) = (2 ^ (d - 1)) ^ 3 := by rw [pow_mul']
          _ ≤ ℓ ^ 3 := Nat.pow_le_pow_left h2d_lo 3
      have h2 : 2 ^ (2 * d) ≤ 2 ^ (3 * (d - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ d * (2 ^ d - 1) ≤ 2 ^ (2 * d) := by
        have : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [two_mul, pow_add]
        rw [this]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact le_trans h3 (le_trans h2 h1)
  · -- a = 2: ℓ ≤ 2^d - 1 ⇒ ℓ^2 ≤ (2^d - 1)^2 < 2^d * (2^d - 1)
    intro ha2 hle
    subst ha2
    have h1 : ℓ ^ 2 ≤ (2 ^ d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 ^ d - 1) ^ 2 < 2 ^ d * (2 ^ d - 1) := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    dsimp only [M] at hle; omega

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

end
