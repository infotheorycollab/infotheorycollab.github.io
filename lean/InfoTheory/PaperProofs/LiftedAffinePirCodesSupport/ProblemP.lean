import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.GraphBarriers
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Section V & Appendix B: Star-Core Reduction and Bounds for Problem (P) (Theorem 6)

Formalizes:
- Definition 2 (`def:problem-p`): Problem (P) on `K_n` and `h_P(n)`.
- Theorem 6 (`thm:problem-p`):
  1. Reduction: If `K_m` (`m ≥ 3`, `n = m - 1`) admits a star-retaining systematic 5-server PIR
     extension with `h` extra parities, then `h_P(n) ≤ h`.
  2. Two-sided bounds for every `n ≥ 2`:
     `max { ⌈(1 + √(8n - 7)) / 2⌉₊, ⌈log₂(n - 1)⌉₊ + 2 } ≤ h_P(n) ≤ 4 ⌈√n⌉₊`.
  3. Exact small values (via Appendix B explicit SAT-free witnesses):
     `h_P(2) = 2`, `h_P(3) = 3`, `h_P(4) = 4`, `h_P(5) = 4`, `h_P(6) = 5`.
-/

open Finset BigOperators
open scoped Classical

namespace InfoTheory.PaperProofs.LiftedAffinePirCodes

/-! ### Definition 2: Problem (P) -/

/-- Problem (P) on `K_n` in dimension `h`: edge points `x : PairIdx n → Fin h → ZMod 2` and vertex
vectors `lam, mu : Fin n → Fin h → ZMod 2` with disjoint supports such that
`(lam y · x e) * (mu y · x e) = 1[y ∈ e]` for all `y : Fin n` and `e : PairIdx n`. -/
def IsProblemPSol (n h : ℕ) : Prop :=
  ∃ (x : PairIdx n → Fin h → ZMod 2) (lam mu : Fin n → Fin h → ZMod 2),
    (∀ y : Fin n, ∀ j : Fin h, lam y j * mu y j = 0) ∧
    (∀ y : Fin n, ∀ e : PairIdx n,
      dotProduct (lam y) (x e) * dotProduct (mu y) (x e) = if memEdge y e then 1 else 0)

/-! ### Theorem 6(2) Upper Bound: `4 ⌈√n⌉` Grid Construction -/

/-- Explicit `4 ⌈√n⌉`-dimensional grid construction solving Problem (P) on `K_n`. -/
theorem problemP_grid_upper (n : ℕ) : IsProblemPSol n (4 * Nat.ceil (Real.sqrt (n : ℝ))) := by
  let ℓ := Nat.ceil (Real.sqrt (n : ℝ))
  have hn_le : n ≤ ℓ * ℓ := by
    have h1 : Real.sqrt (n : ℝ) ≤ (ℓ : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ (ℓ : ℝ) * (ℓ : ℝ) := by
      calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
        _ ≤ (ℓ : ℝ) * (ℓ : ℝ) := mul_le_mul h1 h1 (Real.sqrt_nonneg _) (Nat.cast_nonneg ℓ)
    exact_mod_cast h2
  -- Map `y : Fin n` injectively to `(r_y, c_y) : Fin ℓ × Fin ℓ`.
  have hℓ_pos : ∀ y : Fin n, 0 < ℓ := fun y => by
    by_contra h0
    have : ℓ = 0 := by omega
    rw [this, mul_zero] at hn_le
    exact absurd y.isLt (by omega)
  let rOf : Fin n → Fin ℓ := fun y => ⟨y.val / ℓ, by
    have hpos := hℓ_pos y
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le y.isLt hn_le)⟩
  let cOf : Fin n → Fin ℓ := fun y => ⟨y.val % ℓ, Nat.mod_lt y.val (hℓ_pos y)⟩
  have hrc_inj : ∀ y₁ y₂ : Fin n, rOf y₁ = rOf y₂ → cOf y₁ = cOf y₂ → y₁ = y₂ := by
    intro y₁ y₂ hr hc
    have hdiv : y₁.val / ℓ = y₂.val / ℓ := congrArg Fin.val hr
    have hmod : y₁.val % ℓ = y₂.val % ℓ := congrArg Fin.val hc
    apply Fin.ext
    rw [← Nat.div_add_mod y₁.val ℓ, ← Nat.div_add_mod y₂.val ℓ, hdiv, hmod]
  -- Four blocks of length `ℓ` inside `Fin (4 * ℓ)`:
  -- block 0 (`a_r`): `0 .. ℓ-1`, block 1 (`b_c`): `ℓ .. 2ℓ-1`,
  -- block 2 (`a'_r`): `2ℓ .. 3ℓ-1`, block 3 (`b'_c`): `3ℓ .. 4ℓ-1`.
  let idx0 : Fin ℓ → Fin (4 * ℓ) := fun i => ⟨i.val, by omega⟩
  let idx1 : Fin ℓ → Fin (4 * ℓ) := fun i => ⟨ℓ + i.val, by omega⟩
  let idx2 : Fin ℓ → Fin (4 * ℓ) := fun i => ⟨2 * ℓ + i.val, by omega⟩
  let idx3 : Fin ℓ → Fin (4 * ℓ) := fun i => ⟨3 * ℓ + i.val, by omega⟩
  let lam : Fin n → Fin (4 * ℓ) → ZMod 2 := fun y j =>
    if j = idx0 (rOf y) ∨ j = idx1 (cOf y) then 1 else 0
  let mu : Fin n → Fin (4 * ℓ) → ZMod 2 := fun y j =>
    if j = idx2 (rOf y) ∨ j = idx3 (cOf y) then 1 else 0
  -- Given row colors `ρ : Fin ℓ → ZMod 2 × ZMod 2` and col colors `γ : Fin ℓ → ZMod 2 × ZMod 2`,
  -- build `x : Fin (4 * ℓ) → ZMod 2` with `a_r = ρ(r).1`, `b_c = γ(c).1 + 1`,
  -- `a'_r = ρ(r).2`, `b'_c = γ(c).2 + 1`.
  let mkX (ρ γ : Fin ℓ → ZMod 2 × ZMod 2) : Fin (4 * ℓ) → ZMod 2 := fun j =>
    if h0 : j.val < ℓ then (ρ ⟨j.val, h0⟩).1
    else if h1 : j.val < 2 * ℓ then (γ ⟨j.val - ℓ, by omega⟩).1 + 1
    else if h2 : j.val < 3 * ℓ then (ρ ⟨j.val - 2 * ℓ, by omega⟩).2
    else (γ ⟨j.val - 3 * ℓ, by omega⟩).2 + 1
  -- Evaluate `(lam y · mkX ρ γ) * (mu y · mkX ρ γ) = 1[ρ (rOf y) = γ (cOf y)]`.
  have heval_mkX : ∀ (ρ γ : Fin ℓ → ZMod 2 × ZMod 2) (y : Fin n),
      dotProduct (lam y) (mkX ρ γ) * dotProduct (mu y) (mkX ρ γ) =
        if ρ (rOf y) = γ (cOf y) then 1 else 0 := by
    intro ρ γ y
    have h01 : idx0 (rOf y) ≠ idx1 (cOf y) := fun h => by
      have := congrArg Fin.val h; dsimp [idx0, idx1] at this; have := (rOf y).isLt; omega
    have h23 : idx2 (rOf y) ≠ idx3 (cOf y) := fun h => by
      have := congrArg Fin.val h; dsimp [idx2, idx3] at this; have := (rOf y).isLt; omega
    have hlam : dotProduct (lam y) (mkX ρ γ) = (ρ (rOf y)).1 + (γ (cOf y)).1 + 1 := by
      simp only [dotProduct, lam]
      rw [← Finset.sum_subset (s₁ := {idx0 (rOf y), idx1 (cOf y)}) (Finset.subset_univ _) (by
        intro j _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2])]
      rw [Finset.sum_pair h01]
      have hx0 : mkX ρ γ (idx0 (rOf y)) = (ρ (rOf y)).1 := by
        simp [mkX, idx0, (rOf y).isLt]
      have hx1 : mkX ρ γ (idx1 (cOf y)) = (γ (cOf y)).1 + 1 := by
        have hlt1 : ¬ ℓ + (cOf y).val < ℓ := by omega
        have hlt2 : ℓ + (cOf y).val < 2 * ℓ := by have := (cOf y).isLt; omega
        simp only [mkX, idx1, hlt1, hlt2, ↓reduceDIte]
        have hsub : (⟨ℓ + (cOf y).val - ℓ, by omega⟩ : Fin ℓ) = cOf y :=
          Fin.ext (Nat.add_sub_cancel_left ℓ _)
        rw [hsub]
      simp [hx0, hx1, add_assoc]
    have hmu : dotProduct (mu y) (mkX ρ γ) = (ρ (rOf y)).2 + (γ (cOf y)).2 + 1 := by
      simp only [dotProduct, mu]
      rw [← Finset.sum_subset (s₁ := {idx2 (rOf y), idx3 (cOf y)}) (Finset.subset_univ _) (by
        intro j _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2])]
      rw [Finset.sum_pair h23]
      have hx2 : mkX ρ γ (idx2 (rOf y)) = (ρ (rOf y)).2 := by
        have hlt1 : ¬ 2 * ℓ + (rOf y).val < ℓ := by omega
        have hlt2 : ¬ 2 * ℓ + (rOf y).val < 2 * ℓ := by omega
        have hlt3 : 2 * ℓ + (rOf y).val < 3 * ℓ := by have := (rOf y).isLt; omega
        simp only [mkX, idx2, hlt1, hlt2, hlt3, ↓reduceDIte]
        have hsub : (⟨2 * ℓ + (rOf y).val - 2 * ℓ, by omega⟩ : Fin ℓ) = rOf y :=
          Fin.ext (Nat.add_sub_cancel_left (2 * ℓ) _)
        rw [hsub]
      have hx3 : mkX ρ γ (idx3 (cOf y)) = (γ (cOf y)).2 + 1 := by
        have hlt1 : ¬ 3 * ℓ + (cOf y).val < ℓ := by omega
        have hlt2 : ¬ 3 * ℓ + (cOf y).val < 2 * ℓ := by omega
        have hlt3 : ¬ 3 * ℓ + (cOf y).val < 3 * ℓ := by omega
        simp only [mkX, idx3, hlt1, hlt2, hlt3, ↓reduceDIte]
        have hsub : (⟨3 * ℓ + (cOf y).val - 3 * ℓ, by omega⟩ : Fin ℓ) = cOf y :=
          Fin.ext (Nat.add_sub_cancel_left (3 * ℓ) _)
        rw [hsub]
      simp [hx2, hx3, add_assoc]
    rw [hlam, hmu]
    have hdec : ∀ a b c d : ZMod 2,
        (a + c + 1) * (b + d + 1) = if (a, b) = (c, d) then 1 else 0 := by decide
    exact hdec (ρ (rOf y)).1 (ρ (rOf y)).2 (γ (cOf y)).1 (γ (cOf y)).2
  -- For each edge `e = {u, v}`, assign colors `(ρ_e, γ_e)`.
  let ρOf : PairIdx n → Fin ℓ → ZMod 2 × ZMod 2 := fun e r =>
    let r1 := rOf e.1.1; let c1 := cOf e.1.1
    let r2 := rOf e.1.2; let c2 := cOf e.1.2
    if r1 ≠ r2 ∧ c1 ≠ c2 then
      if r = r1 then (0, 0) else if r = r2 then (0, 1) else (1, 0)
    else if r1 = r2 then
      if r = r1 then (0, 0) else (1, 0)
    else
      if r = r1 ∨ r = r2 then (0, 0) else (1, 0)
  let γOf : PairIdx n → Fin ℓ → ZMod 2 × ZMod 2 := fun e c =>
    let r1 := rOf e.1.1; let c1 := cOf e.1.1
    let r2 := rOf e.1.2; let c2 := cOf e.1.2
    if r1 ≠ r2 ∧ c1 ≠ c2 then
      if c = c1 then (0, 0) else if c = c2 then (0, 1) else (1, 1)
    else if r1 = r2 then
      if c = c1 ∨ c = c2 then (0, 0) else (1, 1)
    else
      if c = c1 then (0, 0) else (1, 1)
  refine ⟨fun e => mkX (ρOf e) (γOf e), lam, mu, ?_, ?_⟩
  · intro y j
    by_cases hj : j.val < 2 * ℓ
    · have hnot : ¬ (j = idx2 (rOf y) ∨ j = idx3 (cOf y)) := by
        rintro (rfl | rfl) <;> dsimp [idx2, idx3] at hj <;> omega
      simp [mu, hnot]
    · have hnot : ¬ (j = idx0 (rOf y) ∨ j = idx1 (cOf y)) := by
        rintro (rfl | rfl) <;> dsimp [idx0, idx1] at hj
        · have := (rOf y).isLt; omega
        · have := (cOf y).isLt; omega
      simp [lam, hnot]
  · intro y e
    rw [heval_mkX]
    suffices hiff : ρOf e (rOf y) = γOf e (cOf y) ↔ memEdge y e by
      by_cases hm : memEdge y e
      · rw [if_pos (hiff.mpr hm), if_pos hm]
      · rw [if_neg (fun h => hm (hiff.mp h)), if_neg hm]
    set r1 := rOf e.1.1; set c1 := cOf e.1.1
    set r2 := rOf e.1.2; set c2 := cOf e.1.2
    have hne_e : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    have hnot_both : ¬ (r1 = r2 ∧ c1 = c2) := fun ⟨hr, hc⟩ => hne_e (hrc_inj _ _ hr hc)
    have h00_01 : ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) := by decide
    have h00_11 : ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) := by decide
    have h01_00 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) := by decide
    have h01_11 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) := by decide
    have h10_00 : ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) := by decide
    have h10_01 : ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) := by decide
    have h10_11 : ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) := by decide
    dsimp only [ρOf, γOf]
    by_cases h1 : rOf e.1.1 ≠ rOf e.1.2 ∧ cOf e.1.1 ≠ cOf e.1.2
    · rw [if_pos h1, if_pos h1]
      constructor
      · intro heq
        by_cases hry1 : rOf y = rOf e.1.1
        · rw [if_pos hry1] at heq
          by_cases hcy1 : cOf y = cOf e.1.1
          · exact Or.inl (hrc_inj y e.1.1 hry1 hcy1)
          · rw [if_neg hcy1] at heq
            by_cases hcy2 : cOf y = cOf e.1.2
            · rw [if_pos hcy2] at heq; exact absurd heq h00_01
            · rw [if_neg hcy2] at heq; exact absurd heq h00_11
        · rw [if_neg hry1] at heq
          by_cases hry2 : rOf y = rOf e.1.2
          · rw [if_pos hry2] at heq
            by_cases hcy1 : cOf y = cOf e.1.1
            · rw [if_pos hcy1] at heq; exact absurd heq h01_00
            · rw [if_neg hcy1] at heq
              by_cases hcy2 : cOf y = cOf e.1.2
              · exact Or.inr (hrc_inj y e.1.2 hry2 hcy2)
              · rw [if_neg hcy2] at heq; exact absurd heq h01_11
          · rw [if_neg hry2] at heq
            by_cases hcy1 : cOf y = cOf e.1.1
            · rw [if_pos hcy1] at heq; exact absurd heq h10_00
            · rw [if_neg hcy1] at heq
              by_cases hcy2 : cOf y = cOf e.1.2
              · rw [if_pos hcy2] at heq; exact absurd heq h10_01
              · rw [if_neg hcy2] at heq; exact absurd heq h10_11
      · rintro (rfl | rfl)
        · simp
        · simp [Ne.symm h1.1, Ne.symm h1.2]
    · rw [if_neg h1, if_neg h1]
      by_cases hr : rOf e.1.1 = rOf e.1.2
      · rw [if_pos hr, if_pos hr]
        constructor
        · intro heq
          by_cases hry : rOf y = rOf e.1.1
          · rw [if_pos hry] at heq
            by_cases hcy : cOf y = cOf e.1.1 ∨ cOf y = cOf e.1.2
            · rcases hcy with hc1 | hc2
              · exact Or.inl (hrc_inj y e.1.1 hry hc1)
              · exact Or.inr (hrc_inj y e.1.2 (hry.trans hr) hc2)
            · rw [if_neg hcy] at heq; exact absurd heq h00_11
          · rw [if_neg hry] at heq
            by_cases hcy : cOf y = cOf e.1.1 ∨ cOf y = cOf e.1.2
            · rw [if_pos hcy] at heq; exact absurd heq h10_00
            · rw [if_neg hcy] at heq; exact absurd heq h10_11
        · rintro (rfl | rfl)
          · simp
          · simp [hr]
      · rw [if_neg hr, if_neg hr]
        have hc : cOf e.1.1 = cOf e.1.2 := by tauto
        constructor
        · intro heq
          by_cases hry : rOf y = rOf e.1.1 ∨ rOf y = rOf e.1.2
          · rw [if_pos hry] at heq
            by_cases hcy : cOf y = cOf e.1.1
            · rcases hry with hr1 | hr2
              · exact Or.inl (hrc_inj y e.1.1 hr1 hcy)
              · exact Or.inr (hrc_inj y e.1.2 hr2 (hcy.trans hc))
            · rw [if_neg hcy] at heq; exact absurd heq h00_11
          · rw [if_neg hry] at heq
            by_cases hcy : cOf y = cOf e.1.1
            · rw [if_pos hcy] at heq; exact absurd heq h10_00
            · rw [if_neg hcy] at heq; exact absurd heq h10_11
        · rintro (rfl | rfl)
          · simp
          · simp [hc]

/-- Minimum dimension `h_P(n)` of Problem (P) on `K_n`. -/
noncomputable def h_P (n : ℕ) : ℕ :=
  @Nat.find (fun h => IsProblemPSol n h) (Classical.decPred _)
    ⟨4 * Nat.ceil (Real.sqrt (n : ℝ)), problemP_grid_upper n⟩

lemma h_P_spec (n : ℕ) : IsProblemPSol n (h_P n) :=
  @Nat.find_spec (fun h => IsProblemPSol n h) (Classical.decPred _)
    ⟨4 * Nat.ceil (Real.sqrt (n : ℝ)), problemP_grid_upper n⟩

lemma h_P_le_of_sol {n h : ℕ} (hsol : IsProblemPSol n h) : h_P n ≤ h :=
  @Nat.find_min' (fun h => IsProblemPSol n h) (Classical.decPred _)
    ⟨4 * Nat.ceil (Real.sqrt (n : ℝ)), problemP_grid_upper n⟩ h hsol

lemma h_P_le_grid (n : ℕ) : h_P n ≤ 4 * Nat.ceil (Real.sqrt (n : ℝ)) :=
  h_P_le_of_sol (problemP_grid_upper n)

/-! ### Theorem 6(1): Star-Core Reduction from `K_{n+1}` to Problem (P) on `K_n` -/

/-- Theorem 6(1): If `K_{n+1}` (`n ≥ 2`) admits a star-retaining systematic 5-server PIR extension
with `h` extra parities, then `h_P(n) ≤ h`. -/
theorem theorem6_reduction {n h : ℕ} (hn : 2 ≤ n)
    (ext5 : StarRetainingFivePir (Finset.univ : Finset (PairIdx (n + 1))) h) :
    h_P n ≤ h := by
  apply h_P_le_of_sol
  let u : Fin (n + 1) := Fin.last n
  let emb : Fin n → Fin (n + 1) := Fin.castSucc
  have hemb_lt_u : ∀ y : Fin n, emb y < u := fun y => by
    simp only [emb, u, Fin.lt_def, Fin.val_castSucc, Fin.val_last]; exact y.isLt
  -- Edge `{emb y, u}` in `K_{n+1}`.
  let edgeU (y : Fin n) : (Finset.univ : Finset (PairIdx (n + 1))) :=
    ⟨⟨(emb y, u), hemb_lt_u y⟩, Finset.mem_univ _⟩
  -- Edge `{emb e.1.1, emb e.1.2}` in `K_{n+1}` for `e : PairIdx n`.
  let edgeV (e : PairIdx n) : (Finset.univ : Finset (PairIdx (n + 1))) :=
    ⟨⟨(emb e.1.1, emb e.1.2), by
      have := e.2; simp only [emb, Fin.lt_def, Fin.val_castSucc] at this ⊢; exact this⟩,
      Finset.mem_univ _⟩
  -- Triangle-sum vectors `x_e ∈ 𝔽₂^h`: `(x_{ww'})_j = z_j(uw) + z_j(ww') + z_j(uw')`.
  let x : PairIdx n → Fin h → ZMod 2 := fun e j =>
    ext5.z j (edgeU e.1.1) + ext5.z j (edgeV e) + ext5.z j (edgeU e.1.2)
  let lam : Fin n → Fin h → ZMod 2 := fun v => indVec (ext5.A (edgeU v))
  let mu : Fin n → Fin h → ZMod 2 := fun v => indVec (ext5.B (edgeU v))
  refine ⟨x, lam, mu, ?_, ?_⟩
  · intro v j
    by_cases hj : j ∈ ext5.A (edgeU v)
    · have hnot := Finset.disjoint_left.mp (ext5.hAB_disj (edgeU v)) hj
      simp [lam, mu, indVec, hj, hnot]
    · simp [lam, mu, indVec, hj]
  · intro v e
    -- Helper: for `Φ = ∑ j ∈ A (edgeU v), z j`, extract equations (i), (ii), (iii) from `hrec4`.
    have hphi : ∀ (S_ex : Finset (Fin h)) (P_st : Finset (Fin (n + 1)))
        (E_ed : Finset (Finset.univ : Finset (PairIdx (n + 1)))),
        (emb v ∉ P_st ∧ u ∉ P_st) →
        (∀ e', e' ∈ E_ed → ¬ memEdge (emb v) e'.val ∧ ¬ memEdge u e'.val) →
        ((∑ j ∈ S_ex, ext5.z j) + cutVec Finset.univ P_st +
          (∑ e' ∈ E_ed, Pi.single e' (1 : ZMod 2)) = Pi.single (edgeU v) 1) →
        (dotProduct (indVec S_ex) (x e) =
          if memEdge v e then 1 else if edgeV e ∈ E_ed then 1 else 0) := by
      intro S_ex P_st E_ed hP_av hE_av hrec
      have hdot : dotProduct (indVec S_ex) (x e) =
          (∑ j ∈ S_ex, ext5.z j (edgeU e.1.1)) +
          (∑ j ∈ S_ex, ext5.z j (edgeV e)) +
          (∑ j ∈ S_ex, ext5.z j (edgeU e.1.2)) := by
        simp only [dotProduct, indVec, x]
        calc ∑ j : Fin h, (if j ∈ S_ex then (1 : ZMod 2) else 0) *
                (ext5.z j (edgeU e.1.1) + ext5.z j (edgeV e) + ext5.z j (edgeU e.1.2))
            = ∑ j : Fin h, if j ∈ S_ex then
                (ext5.z j (edgeU e.1.1) + ext5.z j (edgeV e) + ext5.z j (edgeU e.1.2)) else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          _ = ∑ j ∈ S_ex, (ext5.z j (edgeU e.1.1) + ext5.z j (edgeV e) + ext5.z j (edgeU e.1.2)) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [hdot]
      -- Evaluate `hrec` at any edge `e0` to get `∑ j ∈ S_ex, z j e0 = ...`.
      have heval_rec : ∀ e0,
          (∑ j ∈ S_ex, ext5.z j e0) =
            (if e0 = edgeU v then 1 else 0) + cutVec Finset.univ P_st e0 +
              (if e0 ∈ E_ed then 1 else 0) := by
        intro e0
        have h0 := congrFun hrec e0
        simp only [Pi.add_apply, Finset.sum_apply, Pi.single_apply] at h0
        rw [Finset.sum_ite_eq] at h0
        have hself : ∀ a b : ZMod 2, a + b = a + b := fun _ _ => rfl
        -- In `ZMod 2`, `x + c + d = t ↔ x = t + c + d`.
        have h2 : ∀ a c d t : ZMod 2, a + c + d = t → a = t + c + d := by decide
        exact h2 _ _ _ _ h0
      -- Evaluate `cutVec Finset.univ P_st` on any edge `{a, b}`: `1[a ∈ P_st] + 1[b ∈ P_st]`.
      have hcut_edge : ∀ (a b : Fin (n + 1)) (hab : a < b),
          cutVec Finset.univ P_st ⟨⟨(a, b), hab⟩, Finset.mem_univ _⟩ =
            (if a ∈ P_st then 1 else 0) + (if b ∈ P_st then 1 else 0) := by
        intro a b hab
        simp only [cutVec, Finset.sum_apply, starVec]
        have hne : a ≠ b := ne_of_lt hab
        have hsub : ∑ w ∈ P_st, (if memEdge w ⟨(a, b), hab⟩ then (1 : ZMod 2) else 0) =
            ∑ _w ∈ P_st ∩ {a, b}, (1 : ZMod 2) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext w
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, memEdge]
          exact Finset.mem_filter
        rw [hsub]
        by_cases ha : a ∈ P_st <;> by_cases hb : b ∈ P_st
        · have heq : P_st ∩ {a, b} = {a, b} := by
            ext w
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · exact fun h => h.2
            · rintro (rfl | rfl) <;> simp [ha, hb]
          rw [heq, Finset.sum_pair hne, if_pos ha, if_pos hb]
        · have heq : P_st ∩ {a, b} = {a} := by
            ext w
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, rfl | rfl⟩
              · rfl
              · exact absurd hw hb
            · rintro rfl
              exact ⟨ha, Or.inl rfl⟩
          rw [heq, Finset.sum_singleton, if_pos ha, if_neg hb, add_zero]
        · have heq : P_st ∩ {a, b} = {b} := by
            ext w
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, rfl | rfl⟩
              · exact absurd hw ha
              · rfl
            · rintro rfl
              exact ⟨hb, Or.inr rfl⟩
          rw [heq, Finset.sum_singleton, if_neg ha, if_pos hb, zero_add]
        · have heq : P_st ∩ {a, b} = ∅ := by
            ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨hw, rfl | rfl⟩
            · exact ha hw
            · exact hb hw
          rw [heq, Finset.sum_empty, if_neg ha, if_neg hb, add_zero]
      -- Now substitute `heval_rec` at `edgeU e.1.1`, `edgeV e`, `edgeU e.1.2`.
      rw [heval_rec (edgeU e.1.1), heval_rec (edgeV e), heval_rec (edgeU e.1.2)]
      rw [hcut_edge (emb e.1.1) u (hemb_lt_u e.1.1),
          hcut_edge (emb e.1.1) (emb e.1.2) _,
          hcut_edge (emb e.1.2) u (hemb_lt_u e.1.2)]
      -- Notice `u ∉ P_st`, `edgeU y ∉ E_ed`, and `edgeV e ≠ edgeU v`.
      have hnot1 : edgeU e.1.1 ∉ E_ed := fun hm => (hE_av _ hm).2 (Or.inr rfl)
      have hnot2 : edgeU e.1.2 ∉ E_ed := fun hm => (hE_av _ hm).2 (Or.inr rfl)
      have hneV : edgeV e ≠ edgeU v := fun h => by
        have := congrArg (fun x : (Finset.univ : Finset (PairIdx (n + 1))) => x.val.1.2.val) h
        dsimp [edgeV, edgeU, emb, u] at this
        have := e.1.2.isLt; omega
      have huP : u ∉ P_st := hP_av.2
      rw [if_neg hnot1, if_neg hnot2, if_neg hneV, if_neg huP]
      have hsimp : ∀ a1 a2 b c d : ZMod 2,
          (a1 + (c + 0) + 0) + (0 + (c + d) + b) + (a2 + (d + 0) + 0) = a1 + a2 + b := by decide
      rw [hsimp]
      have heq1 : edgeU e.1.1 = edgeU v ↔ e.1.1 = v := by
        constructor
        · intro h
          have := congrArg (fun x : (Finset.univ : Finset (PairIdx (n + 1))) => x.val.1.1.val) h
          exact Fin.ext (by simpa [edgeU, emb] using this)
        · rintro rfl; rfl
      have heq2 : edgeU e.1.2 = edgeU v ↔ e.1.2 = v := by
        constructor
        · intro h
          have := congrArg (fun x : (Finset.univ : Finset (PairIdx (n + 1))) => x.val.1.1.val) h
          exact Fin.ext (by simpa [edgeU, emb] using this)
        · rintro rfl; rfl
      by_cases hm : memEdge v e
      · rw [if_pos hm]
        have hnotV : edgeV e ∉ E_ed := fun hmem => by
          apply (hE_av (edgeV e) hmem).1
          rcases hm with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [if_neg hnotV, add_zero]
        rcases hm with rfl | rfl
        · have hne12 : e.1.2 ≠ e.1.1 := (ne_of_lt e.2).symm
          rw [if_pos rfl, if_neg (fun h => hne12 (heq2.mp h)), add_zero]
        · have hne12 : e.1.1 ≠ e.1.2 := ne_of_lt e.2
          rw [if_neg (fun h => hne12 (heq1.mp h)), if_pos rfl, zero_add]
      · rw [if_neg hm]
        have hne1 : e.1.1 ≠ v := fun h => hm (Or.inl h.symm)
        have hne2 : e.1.2 ≠ v := fun h => hm (Or.inr h.symm)
        rw [if_neg (fun h => hne1 (heq1.mp h)), if_neg (fun h => hne2 (heq2.mp h)), zero_add, zero_add]
    have h4 := hphi (ext5.A (edgeU v)) (ext5.P4 (edgeU v)) (ext5.E4 (edgeU v))
      (ext5.hP4_avoid (edgeU v)) (ext5.hE4_avoid (edgeU v)) (ext5.hrec4 (edgeU v))
    have h5 := hphi (ext5.B (edgeU v)) (ext5.P5 (edgeU v)) (ext5.E5 (edgeU v))
      (ext5.hP5_avoid (edgeU v)) (ext5.hE5_avoid (edgeU v)) (ext5.hrec5 (edgeU v))
    change dotProduct (indVec (ext5.A (edgeU v))) (x e) *
        dotProduct (indVec (ext5.B (edgeU v))) (x e) = if memEdge v e then 1 else 0
    rw [h4, h5]
    by_cases hm : memEdge v e
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      by_cases hE4 : edgeV e ∈ ext5.E4 (edgeU v)
      · have hE5 : edgeV e ∉ ext5.E5 (edgeU v) :=
          Finset.disjoint_left.mp (ext5.hE_disj (edgeU v)) hE4
        simp [hE4, hE5]
      · simp [hE4]

/-! ### Theorem 6(2) Lower Bounds: Quadratic-Rank and Affine-Subspace Bounds -/

/-- Quadratic-rank lower bound for Problem (P): for every `n ≥ 2`, `n - 1 ≤ Nat.choose (h_P n) 2`
and `⌈(1 + √(8n - 7)) / 2⌉₊ ≤ h_P n`. -/
theorem theorem6_quad_rank_lower {n : ℕ} (hn : 2 ≤ n) :
    n - 1 ≤ Nat.choose (h_P n) 2 ∧
    Nat.ceil ((1 + Real.sqrt (8 * (n : ℝ) - 7)) / 2) ≤ h_P n := by
  set h := h_P n
  rcases h_P_spec n with ⟨x, lam, mu, hdisj, hval⟩
  -- Evaluation map `Ψ : (PairIdx h → ZMod 2) →ₗ[ZMod 2] (PairIdx n → ZMod 2)`
  let Ψ : (PairIdx h → ZMod 2) →ₗ[ZMod 2] (PairIdx n → ZMod 2) :=
    { toFun := fun c e => ∑ p : PairIdx h, c p * x e p.1.1 * x e p.1.2
      map_add' := fun c₁ c₂ => by ext e; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring }
  -- Vertex-incidence vectors `v_y : PairIdx n → ZMod 2 := fun e => if memEdge y e then 1 else 0`.
  let vVec : Fin n → (PairIdx n → ZMod 2) := fun y e => if memEdge y e then 1 else 0
  -- Every `vVec y` lies in `LinearMap.range Ψ` (as `Ψ (wedge (lam y) (mu y))`).
  have hv_in_range : ∀ y : Fin n, vVec y ∈ LinearMap.range Ψ := by
    intro y
    refine ⟨wedge (lam y) (mu y), ?_⟩
    ext e
    let M : Matrix (Fin 1) (Fin h) (ZMod 2) := Matrix.of fun _ j => x e j
    have h1 := congrFun (evalMap_wedge_disjoint M (hdisj y)) 0
    have hlhs : evalMap M (wedge (lam y) (mu y)) 0 = Ψ (wedge (lam y) (mu y)) e := rfl
    have hml : M.mulVec (lam y) 0 = dotProduct (lam y) (x e) := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hmm : M.mulVec (mu y) 0 = dotProduct (mu y) (x e) := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [← hlhs, h1, hml, hmm, hval y e]
  -- `{vVec y | y.val < n - 1}` is linearly independent of size `n - 1`!
  have hv_li : LinearIndependent (ZMod 2) (fun y : Fin (n - 1) => vVec ⟨y.val, by omega⟩) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc y
    -- Evaluate `hc` at the edge `{y, n - 1}`!
    let e_yn : PairIdx n := ⟨(⟨y.val, by omega⟩, ⟨n - 1, by omega⟩), by
      simp only [Fin.lt_def]; omega⟩
    have h0 := congrFun hc e_yn
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single y] at h0
    · have hm : memEdge ⟨y.val, by omega⟩ e_yn := Or.inl rfl
      simpa [vVec, hm] using h0
    · intro y' _ hne
      have hnotm : ¬ memEdge ⟨y'.val, by omega⟩ e_yn := by
        rintro (h1 | h2)
        · exact hne (Fin.ext (by simpa [e_yn] using congrArg Fin.val h1))
        · have := congrArg Fin.val h2; dsimp [e_yn] at this; have := y'.isLt; omega
      simp [vVec, hnotm]
    · intro hm; exact absurd (Finset.mem_univ y) hm
  have hspan_le : Submodule.span (ZMod 2) (Set.range (fun y : Fin (n - 1) => vVec ⟨y.val, by omega⟩)) ≤
      LinearMap.range Ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    exact hv_in_range _
  have hle_choose : n - 1 ≤ Nat.choose h 2 := by
    have h1 := Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hv_li, Fintype.card_fin] at h1
    have h2 := LinearMap.finrank_range_le Ψ
    rw [Module.finrank_pi, card_pairIdx] at h2
    exact le_trans h1 h2
  refine ⟨hle_choose, ?_⟩
  have hmul : 2 * (n - 1) ≤ h * (h - 1) := by
    rw [Nat.choose_two_right] at hle_choose
    have hev : 2 ∣ h * (h - 1) := (Nat.even_mul_pred_self h).two_dvd
    have := Nat.mul_le_mul_left 2 hle_choose
    rwa [Nat.mul_div_cancel' hev] at this
  have hh1 : 1 ≤ h := by
    by_contra h0
    have : h = 0 := by omega
    rw [this] at hmul; simp at hmul; omega
  have hceil := nat_ceil_sqrt_le_of_mul_pred (c := 2 * (n - 1)) hh1 hmul
  have heq_real : (1 + Real.sqrt (8 * (n : ℝ) - 7)) / 2 =
      Real.sqrt (((2 * (n - 1) : ℕ) : ℝ) + 1 / 4) + 1 / 2 := by
    have hsub : ((2 * (n - 1) : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    rw [hsub]
    have h4 : 8 * (n : ℝ) - 7 = 4 * (2 * (n : ℝ) - 2 + 1 / 4) := by ring
    rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rwa [heq_real]

/-- Affine-subspace lower bound for Problem (P): for every `n ≥ 2`, `2 ≤ h_P n`,
`n - 1 ≤ 2 ^ (h_P n - 2)`, and `⌈log₂(n - 1)⌉₊ + 2 ≤ h_P n`. -/
theorem theorem6_affine_subspace_lower {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ h_P n ∧ n - 1 ≤ 2 ^ (h_P n - 2) ∧
    Nat.ceil (Real.logb 2 ((n : ℝ) - 1)) + 2 ≤ h_P n := by
  set h := h_P n
  rcases h_P_spec n with ⟨x, lam, mu, hdisj, hval⟩
  -- Step 1: Distinct edges have distinct points `x e`.
  have hx_inj : Function.Injective x := by
    intro e₁ e₂ heq
    -- Show `e₁` and `e₂` have the exact same endpoints.
    have hmem_eq : ∀ y : Fin n, memEdge y e₁ ↔ memEdge y e₂ := by
      intro y
      have h1 := hval y e₁
      have h2 := hval y e₂
      rw [heq] at h1
      have hite : (if memEdge y e₁ then (1 : ZMod 2) else 0) = if memEdge y e₂ then 1 else 0 :=
        h1.symm.trans h2
      by_cases hm1 : memEdge y e₁ <;> by_cases hm2 : memEdge y e₂
      · exact ⟨fun _ => hm2, fun _ => hm1⟩
      · rw [if_pos hm1, if_neg hm2] at hite; exact absurd hite (by decide)
      · rw [if_neg hm1, if_pos hm2] at hite; exact absurd hite (by decide)
      · exact ⟨fun h => absurd h hm1, fun h => absurd h hm2⟩
    have h1 := (hmem_eq e₁.1.1).mp (Or.inl rfl)
    have h2 := (hmem_eq e₁.1.2).mp (Or.inr rfl)
    rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
    · exfalso; exact ne_of_lt e₁.2 (h11.trans h21.symm)
    · exact Subtype.ext (Prod.ext h11 h22)
    · exfalso; exact not_lt_of_gt e₂.2 (h12 ▸ h21 ▸ e₁.2)
    · exfalso; exact ne_of_lt e₁.2 (h12.trans h22.symm)
  -- Step 2: Fix `y₀ = 0 : Fin n`. It has `n - 1 ≥ 1` incident edges, so `lam y₀ ≠ 0` and `mu y₀ ≠ 0`.
  let y₀ : Fin n := ⟨0, by omega⟩
  let e₀ : PairIdx n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
  have hval0 : dotProduct (lam y₀) (x e₀) * dotProduct (mu y₀) (x e₀) = 1 := by
    have := hval y₀ e₀
    have hm : memEdge y₀ e₀ := Or.inl rfl
    rwa [if_pos hm] at this
  have hlam_ne : lam y₀ ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct, zero_mul] at hval0; exact absurd hval0 (by decide)
  have hmu_ne : mu y₀ ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct, mul_zero] at hval0; exact absurd hval0 (by decide)
  -- Pick `j₁` with `lam y₀ j₁ = 1` and `j₂` with `mu y₀ j₂ = 1`; then `j₁ ≠ j₂` by disjointness!
  have hex_j1 : ∃ j₁ : Fin h, lam y₀ j₁ = 1 := by
    by_contra hall; push Not at hall
    apply hlam_ne; ext j
    have hc : lam y₀ j = 0 ∨ lam y₀ j = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _
    rcases hc with h0 | h1
    · exact h0
    · exact absurd h1 (hall j)
  have hex_j2 : ∃ j₂ : Fin h, mu y₀ j₂ = 1 := by
    by_contra hall; push Not at hall
    apply hmu_ne; ext j
    have hc : mu y₀ j = 0 ∨ mu y₀ j = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _
    rcases hc with h0 | h1
    · exact h0
    · exact absurd h1 (hall j)
  rcases hex_j1 with ⟨j₁, hj₁⟩
  rcases hex_j2 with ⟨j₂, hj₂⟩
  have hj12 : j₁ ≠ j₂ := by
    intro heq; subst heq
    have h0 := hdisj y₀ j₁
    rw [hj₁, hj₂, mul_one] at h0
    exact absurd h0 (by decide)
  have hh2 : 2 ≤ h := by
    have hcard : ({j₁, j₂} : Finset (Fin h)).card = 2 := Finset.card_pair hj12
    have hle := Finset.card_le_univ ({j₁, j₂} : Finset (Fin h))
    rw [hcard, Fintype.card_fin] at hle
    exact hle
  -- Step 3: The affine subspace `A = {z : Fin h → ZMod 2 | lam y₀ · z = 1 ∧ mu y₀ · z = 1}`
  -- has cardinality `2 ^ (h - 2)` because `z j₁` and `z j₂` are uniquely determined by the other `h - 2` coords!
  let A_aff : Finset (Fin h → ZMod 2) :=
    Finset.univ.filter (fun z => dotProduct (lam y₀) z = 1 ∧ dotProduct (mu y₀) z = 1)
  let restIdx : Finset (Fin h) := Finset.univ \ {j₁, j₂}
  have hrest_card : restIdx.card = h - 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({j₁, j₂} : Finset (Fin h)))
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hj12] at h1
    change restIdx.card + 2 = h at h1
    omega
  have hA_card : A_aff.card ≤ 2 ^ (h - 2) := by
    -- Restriction `z ↦ (fun j : restIdx => z j.val)` is injective on `A_aff`!
    have hinj_rest : Set.InjOn (fun (z : Fin h → ZMod 2) (j : restIdx) => z j.val) (A_aff : Set _) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).2
      have hagree : ∀ j : Fin h, j ≠ j₁ → j ≠ j₂ → z₁ j = z₂ j := fun j hne1 hne2 =>
        congrFun heq ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hne1, hne2]⟩⟩
      -- Since `lam y₀ j₂ = 0` (by disjointness) and `lam y₀ j₁ = 1`, `dotProduct (lam y₀) z₁ = dotProduct (lam y₀) z₂` forces `z₁ j₁ = z₂ j₁`.
      have hlam_j2 : lam y₀ j₂ = 0 := by
        have h0 := hdisj y₀ j₂; rwa [hj₂, mul_one] at h0
      have hmu_j1 : mu y₀ j₁ = 0 := by
        have h0 := hdisj y₀ j₁; rwa [hj₁, one_mul] at h0
      have hz_j1 : z₁ j₁ = z₂ j₁ := by
        have hd : dotProduct (lam y₀) z₁ - dotProduct (lam y₀) z₂ = 0 := by rw [h1.1, h2.1, sub_self]
        have hsum : ∑ j : Fin h, lam y₀ j * (z₁ j - z₂ j) = 0 := by
          calc ∑ j : Fin h, lam y₀ j * (z₁ j - z₂ j)
              = ∑ j : Fin h, (lam y₀ j * z₁ j - lam y₀ j * z₂ j) :=
                Finset.sum_congr rfl fun j _ => mul_sub _ _ _
            _ = dotProduct (lam y₀) z₁ - dotProduct (lam y₀) z₂ := Finset.sum_sub_distrib _ _
            _ = 0 := hd
        rw [Finset.sum_eq_single j₁] at hsum
        · rw [hj₁, one_mul] at hsum; exact sub_eq_zero.mp hsum
        · intro j _ hne1
          by_cases hne2 : j = j₂
          · subst hne2; rw [hlam_j2, zero_mul]
          · rw [hagree j hne1 hne2, sub_self, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ j₁) hm
      have hz_j2 : z₁ j₂ = z₂ j₂ := by
        have hd : dotProduct (mu y₀) z₁ - dotProduct (mu y₀) z₂ = 0 := by rw [h1.2, h2.2, sub_self]
        have hsum : ∑ j : Fin h, mu y₀ j * (z₁ j - z₂ j) = 0 := by
          calc ∑ j : Fin h, mu y₀ j * (z₁ j - z₂ j)
              = ∑ j : Fin h, (mu y₀ j * z₁ j - mu y₀ j * z₂ j) :=
                Finset.sum_congr rfl fun j _ => mul_sub _ _ _
            _ = dotProduct (mu y₀) z₁ - dotProduct (mu y₀) z₂ := Finset.sum_sub_distrib _ _
            _ = 0 := hd
        rw [Finset.sum_eq_single j₂] at hsum
        · rw [hj₂, one_mul] at hsum; exact sub_eq_zero.mp hsum
        · intro j _ hne2
          by_cases hne1 : j = j₁
          · subst hne1; rw [hmu_j1, zero_mul]
          · rw [hagree j hne1 hne2, sub_self, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ j₂) hm
      ext j
      by_cases h1' : j = j₁
      · rwa [h1']
      · by_cases h2' : j = j₂
        · rwa [h2']
        · exact hagree j h1' h2'
    calc A_aff.card
        = (A_aff.image (fun z (j : restIdx) => z j.val)).card :=
          (Finset.card_image_of_injOn hinj_rest).symm
      _ ≤ (Finset.univ : Finset (restIdx → ZMod 2)).card := Finset.card_le_univ _
      _ = 2 ^ (h - 2) := by
          rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe, hrest_card]
  -- Step 4: All `n - 1` incident edges `{y₀, k}` (`k ≥ 1`) map injectively into `A_aff`!
  let incEdge : Fin (n - 1) → PairIdx n := fun k =>
    ⟨(y₀, ⟨k.val + 1, by omega⟩), by simp [y₀, Fin.lt_def]⟩
  have hinc_inj : Function.Injective (fun k => x (incEdge k)) := fun k₁ k₂ heq => by
    have h1 := hx_inj heq
    have h2 := congrArg (fun e : PairIdx n => e.1.2.val) h1
    dsimp [incEdge] at h2
    exact Fin.ext (by omega)
  have hinc_mem : ∀ k : Fin (n - 1), x (incEdge k) ∈ A_aff := by
    intro k
    have hv := hval y₀ (incEdge k)
    have hm : memEdge y₀ (incEdge k) := Or.inl rfl
    rw [if_pos hm] at hv
    have h1 : dotProduct (lam y₀) (x (incEdge k)) = 1 := by
      have hc : dotProduct (lam y₀) (x (incEdge k)) = 0 ∨ dotProduct (lam y₀) (x (incEdge k)) = 1 :=
        (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _
      rcases hc with h0 | h1
      · rw [h0, zero_mul] at hv; exact absurd hv (by decide)
      · exact h1
    have h2 : dotProduct (mu y₀) (x (incEdge k)) = 1 := by
      have hc : dotProduct (mu y₀) (x (incEdge k)) = 0 ∨ dotProduct (mu y₀) (x (incEdge k)) = 1 :=
        (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _
      rcases hc with h0 | h1
      · rw [h0, mul_zero] at hv; exact absurd hv (by decide)
      · exact h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  have hn1_le : n - 1 ≤ 2 ^ (h - 2) := by
    calc n - 1 = ((Finset.univ : Finset (Fin (n - 1))).image (fun k => x (incEdge k))).card := by
            rw [Finset.card_image_of_injective _ hinc_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ A_aff.card := Finset.card_le_card fun z hz => by
            rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩; exact hinc_mem k
      _ ≤ 2 ^ (h - 2) := hA_card
  refine ⟨hh2, hn1_le, ?_⟩
  -- Deduce `⌈log₂(n - 1)⌉₊ + 2 ≤ h`.
  have hlog : Real.logb 2 ((n : ℝ) - 1) ≤ ((h - 2 : ℕ) : ℝ) := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hreal : (n : ℝ) - 1 ≤ (2 : ℝ) ^ (h - 2) := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hn1_le
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hn1_pos]
    simpa [Real.rpow_natCast] using hreal
  have hceil : Nat.ceil (Real.logb 2 ((n : ℝ) - 1)) ≤ h - 2 := Nat.ceil_le.mpr hlog
  omega

/-- Combined Theorem 6(2) two-sided bounds for every `n ≥ 2`. -/
theorem theorem6_two_sided_bounds {n : ℕ} (hn : 2 ≤ n) :
    max (Nat.ceil ((1 + Real.sqrt (8 * (n : ℝ) - 7)) / 2))
        (Nat.ceil (Real.logb 2 ((n : ℝ) - 1)) + 2) ≤ h_P n ∧
    h_P n ≤ 4 * Nat.ceil (Real.sqrt (n : ℝ)) :=
  ⟨max_le (theorem6_quad_rank_lower hn).2 (theorem6_affine_subspace_lower hn).2.2, h_P_le_grid n⟩

/-! ### Appendix B: Explicit Small-Dimension Witnesses and Exact Values `h_P(2..6) = 2, 3, 4, 4, 5` -/

/-- Helper: convert a list of 0/1 `ℕ` entries of length `h` to `Fin h → ZMod 2`. -/
private def mkVec {h : ℕ} (L : List ℕ) : Fin h → ZMod 2 :=
  fun j => (L.getD j.val 0 : ZMod 2)

/-- Decidable verification of a concrete Problem (P) witness `(x, lam, mu)`. -/
private lemma isProblemPSol_of_witness {n h : ℕ}
    (x : PairIdx n → Fin h → ZMod 2) (lam mu : Fin n → Fin h → ZMod 2)
    (h1 : ∀ y : Fin n, ∀ j : Fin h, lam y j * mu y j = 0)
    (h2 : ∀ y : Fin n, ∀ e : PairIdx n,
      dotProduct (lam y) (x e) * dotProduct (mu y) (x e) = if memEdge y e then 1 else 0) :
    IsProblemPSol n h :=
  ⟨x, lam, mu, h1, h2⟩

theorem h_P_two : h_P 2 = 2 := by
  have hlo := (theorem6_affine_subspace_lower (n := 2) (by omega)).1
  have hup : h_P 2 ≤ 2 := by
    apply h_P_le_of_sol
    let lam : Fin 2 → Fin 2 → ZMod 2 := fun _ => mkVec [1, 0]
    let mu : Fin 2 → Fin 2 → ZMod 2 := fun _ => mkVec [0, 1]
    let x : PairIdx 2 → Fin 2 → ZMod 2 := fun _ => mkVec [1, 1]
    exact isProblemPSol_of_witness x lam mu (by decide) (by decide)
  omega

theorem h_P_three : h_P 3 = 3 := by
  have hlo : 3 ≤ h_P 3 := by
    have hq := (theorem6_quad_rank_lower (n := 3) (by omega)).1
    have haff := (theorem6_affine_subspace_lower (n := 3) (by omega)).2.1
    by_contra hlt
    have hle : h_P 3 ≤ 2 := by omega
    have hch : Nat.choose (h_P 3) 2 ≤ Nat.choose 2 2 := Nat.choose_le_choose 2 hle
    norm_num at hch; omega
  have hup : h_P 3 ≤ 3 := by
    apply h_P_le_of_sol
    let lam : Fin 3 → Fin 3 → ZMod 2 := fun y =>
      match y.val with
      | 0 => mkVec [1, 0, 0]
      | 1 => mkVec [0, 1, 0]
      | _ => mkVec [0, 0, 1]
    let mu : Fin 3 → Fin 3 → ZMod 2 := fun y =>
      match y.val with
      | 0 => mkVec [0, 1, 1]
      | 1 => mkVec [1, 0, 1]
      | _ => mkVec [1, 1, 0]
    let x : PairIdx 3 → Fin 3 → ZMod 2 := fun e =>
      match e.1.1.val, e.1.2.val with
      | 0, 1 => mkVec [1, 1, 0]
      | 0, 2 => mkVec [1, 0, 1]
      | _, _ => mkVec [0, 1, 1]
    exact isProblemPSol_of_witness x lam mu (by decide) (by decide)
  omega

theorem h_P_four : h_P 4 = 4 := by
  have hlo : 4 ≤ h_P 4 := by
    have haff := (theorem6_affine_subspace_lower (n := 4) (by omega)).2.1
    by_contra hlt
    have hle : h_P 4 - 2 ≤ 1 := by omega
    have hpow : 2 ^ (h_P 4 - 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hup : h_P 4 ≤ 4 := by
    apply h_P_le_of_sol
    let lam : Fin 4 → Fin 4 → ZMod 2 := fun y j => if j = y then 1 else 0
    let mu : Fin 4 → Fin 4 → ZMod 2 := fun y j => if j = y then 0 else 1
    let x : PairIdx 4 → Fin 4 → ZMod 2 := fun e j => if j = e.1.1 ∨ j = e.1.2 then 1 else 0
    exact isProblemPSol_of_witness x lam mu (by decide) (by decide)
  omega

theorem h_P_five : h_P 5 = 4 := by
  have hlo : 4 ≤ h_P 5 := by
    have haff := (theorem6_affine_subspace_lower (n := 5) (by omega)).2.1
    by_contra hlt
    have hle : h_P 5 - 2 ≤ 1 := by omega
    have hpow : 2 ^ (h_P 5 - 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hup : h_P 5 ≤ 4 := by
    apply h_P_le_of_sol
    let lam : Fin 5 → Fin 4 → ZMod 2 := fun y =>
      match y.val with
      | 0 => mkVec [0, 1, 1, 0]
      | 1 => mkVec [0, 0, 1, 1]
      | 2 => mkVec [0, 0, 1, 0]
      | 3 => mkVec [0, 1, 0, 1]
      | _ => mkVec [0, 1, 0, 0]
    let mu : Fin 5 → Fin 4 → ZMod 2 := fun y =>
      match y.val with
      | 0 => mkVec [0, 0, 0, 1]
      | 1 => mkVec [1, 1, 0, 0]
      | 2 => mkVec [1, 0, 0, 1]
      | 3 => mkVec [1, 0, 0, 0]
      | _ => mkVec [1, 0, 1, 0]
    let x : PairIdx 5 → Fin 4 → ZMod 2 := fun e =>
      match e.1.1.val, e.1.2.val with
      | 0, 1 => mkVec [0, 1, 0, 1]
      | 0, 2 => mkVec [0, 0, 1, 1]
      | 0, 3 => mkVec [1, 0, 1, 1]
      | 0, 4 => mkVec [1, 1, 0, 1]
      | 1, 2 => mkVec [1, 0, 1, 0]
      | 1, 3 => mkVec [1, 0, 0, 1]
      | 1, 4 => mkVec [0, 1, 1, 0]
      | 2, 3 => mkVec [1, 1, 1, 0]
      | 2, 4 => mkVec [0, 1, 1, 1]
      | _, _ => mkVec [1, 1, 0, 0]
    exact isProblemPSol_of_witness x lam mu (by decide) (by decide)
  omega

theorem h_P_six : h_P 6 = 5 := by
  have hlo : 5 ≤ h_P 6 := by
    have haff := (theorem6_affine_subspace_lower (n := 6) (by omega)).2.1
    by_contra hlt
    have hle : h_P 6 - 2 ≤ 2 := by omega
    have hpow : 2 ^ (h_P 6 - 2) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hup : h_P 6 ≤ 5 := by
    apply h_P_le_of_sol
    let lam : Fin 6 → Fin 5 → ZMod 2 := fun y =>
      match y.val with
      | 0 => mkVec [0, 0, 1, 1, 0]
      | 1 => mkVec [0, 0, 0, 1, 1]
      | 2 => mkVec [0, 0, 0, 1, 0]
      | 3 => mkVec [0, 0, 1, 0, 1]
      | 4 => mkVec [1, 0, 1, 0, 0]
      | _ => mkVec [0, 1, 0, 1, 0]
    let mu : Fin 6 → Fin 5 → ZMod 2 := fun y =>
      match y.val with
      | 0 => mkVec [0, 0, 0, 0, 1]
      | 1 => mkVec [0, 1, 1, 0, 0]
      | 2 => mkVec [0, 1, 0, 0, 1]
      | 3 => mkVec [0, 1, 0, 0, 0]
      | 4 => mkVec [0, 1, 0, 1, 0]
      | _ => mkVec [1, 0, 0, 0, 0]
    let x : PairIdx 6 → Fin 5 → ZMod 2 := fun e =>
      match e.1.1.val, e.1.2.val with
      | 0, 1 => mkVec [0, 0, 1, 0, 1]
      | 0, 2 => mkVec [0, 0, 0, 1, 1]
      | 0, 3 => mkVec [0, 1, 0, 1, 1]
      | 0, 4 => mkVec [0, 1, 1, 0, 1]
      | 0, 5 => mkVec [1, 1, 1, 0, 1]
      | 1, 2 => mkVec [0, 1, 0, 1, 0]
      | 1, 3 => mkVec [0, 1, 0, 0, 1]
      | 1, 4 => mkVec [0, 0, 1, 1, 0]
      | 1, 5 => mkVec [1, 0, 1, 1, 0]
      | 2, 3 => mkVec [0, 1, 1, 1, 0]
      | 2, 4 => mkVec [0, 0, 1, 1, 1]
      | 2, 5 => mkVec [1, 0, 1, 1, 1]
      | 3, 4 => mkVec [0, 1, 1, 0, 0]
      | 3, 5 => mkVec [1, 1, 1, 0, 0]
      | _, _ => mkVec [1, 0, 0, 1, 0]
    exact isProblemPSol_of_witness x lam mu (by decide) (by decide)
  omega

/-- Summary of exact small values `h_P(2..6) = 2, 3, 4, 4, 5` (Theorem 6(2) & Appendix B). -/
theorem theorem6_exact_small_values :
    h_P 2 = 2 ∧ h_P 3 = 3 ∧ h_P 4 = 4 ∧ h_P 5 = 4 ∧ h_P 6 = 5 :=
  ⟨h_P_two, h_P_three, h_P_four, h_P_five, h_P_six⟩

end InfoTheory.PaperProofs.LiftedAffinePirCodes
