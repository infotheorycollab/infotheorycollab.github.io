import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.LocalVarPinCell

/-!
# Single-Cell Perturbation Lower Bounds for Lemma 7

Combining `LocalVarSetup`, `LocalVarTransfer`, and `LocalVarPinCell`, this file proves the two
master single-cell lower bounds on `F_block (cellPerturb j src dst ... ν) - F_block ν`:
1. `cellPerturb_mismatch_change_fwd` / `cellPerturb_mismatch_change_rev`: single-cell mismatch
   change from `blockMismatch_replaceCell_approx`.
2. `single_cell_forward_F_lb`: forward perturbation (`0^{6L'} → patCell L' u`) lower bound on
   `F_block ν' - F_block ν`, uniform over `j : Fin J` and `J`.
3. `single_cell_reverse_F_lb`: reverse perturbation (`patCell L' u → 0^{6L'}`) lower bound on
   `F_block ν' - F_block ν`, uniform over `j : Fin J` and `J`.
-/

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

open scoped BigOperators
open InfoTheory

/-! ### 1. Mismatch Change Under Single-Cell Perturbation -/

/-- Expected mismatch change under a forward single-cell perturbation `0^{6L'} → patCell L' u`. -/
lemma cellPerturb_mismatch_change_fwd {J L' τ : ℕ} (hL : τ < L')
    (j : Fin J) (u : Fin τ → Bool)
    (hne : (fun _ : Fin (6 * L') => false) ≠ patCell L' u)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool))) (Δ_mis : ℝ) :
    let ν' := cellPerturb j (fun _ => false) (patCell L' u) hne ε hε0 hε1 ν
    let b := ∑ bx : Bool × (Fin (J * (6 * L')) → Bool),
      if getCell j bx.2 = fun _ => false then ν.pmf bx else 0
    let u_ext : ℕ → Bool := fun k => if h : k < τ then u ⟨k, h⟩ else false
    |(d_nu ν' - d_nu ν) - ε * b * Δ_mis| ≤
      ε * b * (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
        6 * (1 / 2 : ℝ) ^ L') := by
  intro ν' b u_ext
  let N := J * (6 * L')
  let mis : Bool × (Fin N → Bool) → ℝ := fun bx =>
    ∑ t : Fin N, |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|
  have hd_diff : d_nu ν' - d_nu ν =
      ε * ∑ bx : Bool × (Fin N → Bool),
        if getCell j bx.2 = fun _ => false then
          ν.pmf bx * (mis (bx.1, replaceCell j (patCell L' u) bx.2) - mis bx)
        else 0 := by
    unfold d_nu
    rw [← Finset.sum_sub_distrib]
    have hsplit : (∑ bx : Bool × (Fin N → Bool), (ν'.pmf bx * mis bx - ν.pmf bx * mis bx)) =
        (∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = patCell L' u then
            ε * ν.pmf (bx.1, replaceCell j (fun _ => false) bx.2) * mis bx else 0) -
        (∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = fun _ => false then ε * ν.pmf bx * mis bx else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun bx _ => ?_
      dsimp only [ν', cellPerturb]
      by_cases h0 : getCell j bx.2 = fun _ => false
      · have h1 : getCell j bx.2 ≠ patCell L' u := fun h => hne (h0.symm.trans h)
        rw [if_pos h0, if_neg h1, if_pos h0]; ring
      · rw [if_neg h0, if_neg h0, sub_zero]
        by_cases h1 : getCell j bx.2 = patCell L' u
        · rw [if_pos h1, if_pos h1]; ring
        · rw [if_neg h1, if_neg h1]; ring
    rw [hsplit]
    have hbij : (∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = patCell L' u then
            ε * ν.pmf (bx.1, replaceCell j (fun _ => false) bx.2) * mis bx else 0) =
        ∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = fun _ => false then
            ε * ν.pmf bx * mis (bx.1, replaceCell j (patCell L' u) bx.2) else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun bx _ => (bx.1, replaceCell j (fun _ => false) bx.2))
        (fun bx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; exact getCell_replaceCell_self j _ _⟩)
        (fun bx₁ h1 bx₂ h2 heq => by
          have hg1 := (Finset.mem_filter.mp h1).2
          have hg2 := (Finset.mem_filter.mp h2).2
          have hs : bx₁.1 = bx₂.1 := (Prod.mk.inj heq).1
          have hx : replaceCell j (fun _ => false) bx₁.2 = replaceCell j (fun _ => false) bx₂.2 :=
            (Prod.mk.inj heq).2
          have hx' : bx₁.2 = bx₂.2 := by
            calc bx₁.2 = replaceCell j (patCell L' u) (replaceCell j (fun _ => false) bx₁.2) := by
                  rw [replaceCell_replaceCell, ← hg1, replaceCell_getCell]
              _ = replaceCell j (patCell L' u) (replaceCell j (fun _ => false) bx₂.2) := by rw [hx]
              _ = bx₂.2 := by rw [replaceCell_replaceCell, ← hg2, replaceCell_getCell]
          exact Prod.ext hs hx')
        (fun bx h => by
          have hg := (Finset.mem_filter.mp h).2
          refine ⟨(bx.1, replaceCell j (patCell L' u) bx.2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; exact getCell_replaceCell_self j _ _⟩, ?_⟩
          exact Prod.ext rfl (by rw [replaceCell_replaceCell, ← hg, replaceCell_getCell]))
        fun bx h => by
          have hg := (Finset.mem_filter.mp h).2
          dsimp only
          rw [replaceCell_replaceCell, ← hg, replaceCell_getCell]
    rw [hbij, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bx _ => by by_cases h : getCell j bx.2 = fun _ => false <;> simp [h] <;> ring
  rw [hd_diff]
  have hrew : ε * (∑ bx : Bool × (Fin N → Bool),
        if getCell j bx.2 = fun _ => false then
          ν.pmf bx * (mis (bx.1, replaceCell j (patCell L' u) bx.2) - mis bx)
        else 0) - ε * b * Δ_mis =
      ε * ∑ bx : Bool × (Fin N → Bool),
        if getCell j bx.2 = fun _ => false then
          ν.pmf bx * ((mis (bx.1, replaceCell j (patCell L' u) bx.2) - mis bx) - Δ_mis)
        else 0 := by
    dsimp only [b]; rw [mul_assoc, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
  rw [hrew, abs_mul, abs_of_nonneg hε0]
  have hsum_le : |∑ bx : Bool × (Fin N → Bool),
        if getCell j bx.2 = fun _ => false then
          ν.pmf bx * ((mis (bx.1, replaceCell j (patCell L' u) bx.2) - mis bx) - Δ_mis)
        else 0| ≤
      b * (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
        6 * (1 / 2 : ℝ) ^ L') := by
    calc |∑ bx : Bool × (Fin N → Bool),
            if getCell j bx.2 = fun _ => false then
              ν.pmf bx * ((mis (bx.1, replaceCell j (patCell L' u) bx.2) - mis bx) - Δ_mis)
            else 0|
        ≤ ∑ bx : Bool × (Fin N → Bool),
            |if getCell j bx.2 = fun _ => false then
              ν.pmf bx * ((mis (bx.1, replaceCell j (patCell L' u) bx.2) - mis bx) - Δ_mis)
            else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ bx : Bool × (Fin N → Bool),
            (if getCell j bx.2 = fun _ => false then ν.pmf bx else 0) *
              (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
                6 * (1 / 2 : ℝ) ^ L') := by
          refine Finset.sum_le_sum fun bx _ => ?_
          by_cases h0 : getCell j bx.2 = fun _ => false
          · rw [if_pos h0, if_pos h0, abs_mul, abs_of_nonneg (ν.nonneg bx)]
            refine mul_le_mul_of_nonneg_left ?_ (ν.nonneg bx)
            have hbm := blockMismatch_replaceCell_approx hL j u bx.1 bx.2 h0 Δ_mis
            have hmis_eq : ∀ (s₀ : Bool) (x : Fin N → Bool),
                mis (s₀, x) = ∑ t : Fin N, |boolToReal (x t) - beliefNat s₀ x t.1| := fun _ _ => rfl
            rw [hmis_eq, hmis_eq]; exact hbm
          · rw [if_neg h0, if_neg h0, abs_zero, zero_mul]
      _ = b * (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
            6 * (1 / 2 : ℝ) ^ L') := by rw [← Finset.sum_mul]
  calc ε * |∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = fun _ => false then
            ν.pmf bx * ((mis (bx.1, replaceCell j (patCell L' u) bx.2) - mis bx) - Δ_mis)
          else 0|
      ≤ ε * (b * (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
          6 * (1 / 2 : ℝ) ^ L')) := mul_le_mul_of_nonneg_left hsum_le hε0
    _ = ε * b * (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
          6 * (1 / 2 : ℝ) ^ L') := by ring

/-- Expected mismatch change under a reverse single-cell perturbation `patCell L' u → 0^{6L'}`. -/
lemma cellPerturb_mismatch_change_rev {J L' τ : ℕ} (hL : τ < L')
    (j : Fin J) (u : Fin τ → Bool)
    (hne : patCell L' u ≠ fun _ : Fin (6 * L') => false)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool))) (Δ_mis : ℝ) :
    let ν' := cellPerturb j (patCell L' u) (fun _ => false) hne ε hε0 hε1 ν
    let b := ∑ bx : Bool × (Fin (J * (6 * L')) → Bool),
      if getCell j bx.2 = patCell L' u then ν.pmf bx else 0
    let u_ext : ℕ → Bool := fun k => if h : k < τ then u ⟨k, h⟩ else false
    |(d_nu ν' - d_nu ν) - (-(ε * b * Δ_mis))| ≤
      ε * b * (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
        6 * (1 / 2 : ℝ) ^ L') := by
  intro ν' b u_ext
  let N := J * (6 * L')
  let mis : Bool × (Fin N → Bool) → ℝ := fun bx =>
    ∑ t : Fin N, |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|
  have hd_diff : d_nu ν' - d_nu ν =
      -(ε * ∑ bx : Bool × (Fin N → Bool),
        if getCell j bx.2 = patCell L' u then
          ν.pmf bx * (mis bx - mis (bx.1, replaceCell j (fun _ => false) bx.2))
        else 0) := by
    unfold d_nu
    rw [← Finset.sum_sub_distrib]
    have hsplit : (∑ bx : Bool × (Fin N → Bool), (ν'.pmf bx * mis bx - ν.pmf bx * mis bx)) =
        (∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = fun _ => false then
            ε * ν.pmf (bx.1, replaceCell j (patCell L' u) bx.2) * mis bx else 0) -
        (∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = patCell L' u then ε * ν.pmf bx * mis bx else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun bx _ => ?_
      dsimp only [ν', cellPerturb]
      by_cases h0 : getCell j bx.2 = patCell L' u
      · have h1 : getCell j bx.2 ≠ fun _ => false := fun h => hne (h0.symm.trans h)
        rw [if_pos h0, if_neg h1, if_pos h0]; ring
      · rw [if_neg h0, if_neg h0, sub_zero]
        by_cases h1 : getCell j bx.2 = fun _ => false
        · rw [if_pos h1, if_pos h1]; ring
        · rw [if_neg h1, if_neg h1]; ring
    rw [hsplit]
    have hbij : (∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = fun _ => false then
            ε * ν.pmf (bx.1, replaceCell j (patCell L' u) bx.2) * mis bx else 0) =
        ∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = patCell L' u then
            ε * ν.pmf bx * mis (bx.1, replaceCell j (fun _ => false) bx.2) else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun bx _ => (bx.1, replaceCell j (patCell L' u) bx.2))
        (fun bx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; exact getCell_replaceCell_self j _ _⟩)
        (fun bx₁ h1 bx₂ h2 heq => by
          have hg1 := (Finset.mem_filter.mp h1).2
          have hg2 := (Finset.mem_filter.mp h2).2
          have hs : bx₁.1 = bx₂.1 := (Prod.mk.inj heq).1
          have hx : replaceCell j (patCell L' u) bx₁.2 = replaceCell j (patCell L' u) bx₂.2 :=
            (Prod.mk.inj heq).2
          have hx' : bx₁.2 = bx₂.2 := by
            calc bx₁.2 = replaceCell j (fun _ => false) (replaceCell j (patCell L' u) bx₁.2) := by
                  rw [replaceCell_replaceCell, ← hg1, replaceCell_getCell]
              _ = replaceCell j (fun _ => false) (replaceCell j (patCell L' u) bx₂.2) := by rw [hx]
              _ = bx₂.2 := by rw [replaceCell_replaceCell, ← hg2, replaceCell_getCell]
          exact Prod.ext hs hx')
        (fun bx h => by
          have hg := (Finset.mem_filter.mp h).2
          refine ⟨(bx.1, replaceCell j (fun _ => false) bx.2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; exact getCell_replaceCell_self j _ _⟩, ?_⟩
          exact Prod.ext rfl (by rw [replaceCell_replaceCell, ← hg, replaceCell_getCell]))
        fun bx h => by
          have hg := (Finset.mem_filter.mp h).2
          dsimp only
          rw [replaceCell_replaceCell, ← hg, replaceCell_getCell]
    rw [hbij, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun bx _ => by by_cases h : getCell j bx.2 = patCell L' u <;> simp [h] <;> ring
  rw [hd_diff]
  have hrew : -(ε * ∑ bx : Bool × (Fin N → Bool),
        if getCell j bx.2 = patCell L' u then
          ν.pmf bx * (mis bx - mis (bx.1, replaceCell j (fun _ => false) bx.2))
        else 0) - -(ε * b * Δ_mis) =
      -(ε * ∑ bx : Bool × (Fin N → Bool),
        if getCell j bx.2 = patCell L' u then
          ν.pmf bx * ((mis bx - mis (bx.1, replaceCell j (fun _ => false) bx.2)) - Δ_mis)
        else 0) := by
    dsimp only [b]
    have h1 : ε * (∑ bx : Bool × (Fin N → Bool), if getCell j bx.2 = patCell L' u then ν.pmf bx else 0) * Δ_mis =
        ε * ∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = patCell L' u then ν.pmf bx * Δ_mis else 0 := by
      rw [mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
    rw [h1]
    have h2 : (∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = patCell L' u then
            ν.pmf bx * ((mis bx - mis (bx.1, replaceCell j (fun _ => false) bx.2)) - Δ_mis)
          else 0) =
        (∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = patCell L' u then
            ν.pmf bx * (mis bx - mis (bx.1, replaceCell j (fun _ => false) bx.2))
          else 0) -
        (∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = patCell L' u then ν.pmf bx * Δ_mis else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
    rw [h2]; ring
  rw [hrew, abs_neg, abs_mul, abs_of_nonneg hε0]
  have hsum_le : |∑ bx : Bool × (Fin N → Bool),
        if getCell j bx.2 = patCell L' u then
          ν.pmf bx * ((mis bx - mis (bx.1, replaceCell j (fun _ => false) bx.2)) - Δ_mis)
        else 0| ≤
      b * (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
        6 * (1 / 2 : ℝ) ^ L') := by
    calc |∑ bx : Bool × (Fin N → Bool),
            if getCell j bx.2 = patCell L' u then
              ν.pmf bx * ((mis bx - mis (bx.1, replaceCell j (fun _ => false) bx.2)) - Δ_mis)
            else 0|
        ≤ ∑ bx : Bool × (Fin N → Bool),
            |if getCell j bx.2 = patCell L' u then
              ν.pmf bx * ((mis bx - mis (bx.1, replaceCell j (fun _ => false) bx.2)) - Δ_mis)
            else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ bx : Bool × (Fin N → Bool),
            (if getCell j bx.2 = patCell L' u then ν.pmf bx else 0) *
              (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
                6 * (1 / 2 : ℝ) ^ L') := by
          refine Finset.sum_le_sum fun bx _ => ?_
          by_cases h0 : getCell j bx.2 = patCell L' u
          · rw [if_pos h0, if_pos h0, abs_mul, abs_of_nonneg (ν.nonneg bx)]
            refine mul_le_mul_of_nonneg_left ?_ (ν.nonneg bx)
            let x₀ := replaceCell j (fun _ => false) bx.2
            have hx₀ : getCell j x₀ = fun _ => false := getCell_replaceCell_self j _ _
            have hx₁ : replaceCell j (patCell L' u) x₀ = bx.2 := by
              dsimp only [x₀]; rw [replaceCell_replaceCell, ← h0, replaceCell_getCell]
            have hbm := blockMismatch_replaceCell_approx hL j u bx.1 x₀ hx₀ Δ_mis
            rw [hx₁] at hbm
            exact hbm
          · rw [if_neg h0, if_neg h0, abs_zero, zero_mul]
      _ = b * (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
            6 * (1 / 2 : ℝ) ^ L') := by rw [← Finset.sum_mul]
  calc ε * |∑ bx : Bool × (Fin N → Bool),
          if getCell j bx.2 = patCell L' u then
            ν.pmf bx * ((mis bx - mis (bx.1, replaceCell j (fun _ => false) bx.2)) - Δ_mis)
          else 0|
      ≤ ε * (b * (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
          6 * (1 / 2 : ℝ) ^ L')) := mul_le_mul_of_nonneg_left hsum_le hε0
    _ = ε * b * (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
          6 * (1 / 2 : ℝ) ^ L') := by ring

/-! ### 2. Good-Trigger Coupling and Bad-Trigger Entropy Error Bound -/

/-- The inner `3 * L'` pattern corresponding to `patCell L' u`: `u` placed at offset `L'`. -/
def innerPat (L' : ℕ) {τ : ℕ} (u : Fin τ → Bool) : Fin (3 * L') → Bool :=
  fun t => if h : L' ≤ t.1 ∧ t.1 < L' + τ then u ⟨t.1 - L', by omega⟩ else false

lemma getInner_patCell {J L' τ : ℕ} (j : Fin J) (u : Fin τ → Bool)
    (x : Fin (J * (6 * L')) → Bool) :
    getInner j (replaceCell j (patCell L' u) x) = innerPat L' u := by
  funext t; unfold getInner replaceCell patCell innerPat; dsimp only
  have ht := t.2
  have h1 : (j.1 + 1) * (6 * L') = j.1 * (6 * L') + 6 * L' := by ring
  rw [dif_pos ⟨by omega, by omega⟩]
  by_cases h2 : L' ≤ t.1 ∧ t.1 < L' + τ
  · rw [dif_pos ⟨by omega, by omega⟩, dif_pos h2]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [dif_neg (by omega), dif_neg h2]

/-- Good-entry event at cell `j`: the trapdoor state at `base0 + L'` is `false`. -/
def GoodEnter {J L' : ℕ} (j : Fin J) (s₀ : Bool) (x c : Fin (J * (6 * L')) → Bool) : Prop :=
  stateAt s₀ x c ⟨j.1 * (6 * L') + L', by
    have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
    have h2 : (j.1 + 1) * (6 * L') = j.1 * (6 * L') + 6 * L' := by ring
    omega⟩ = false

instance {J L' : ℕ} (j : Fin J) (s₀ : Bool) (x c : Fin (J * (6 * L')) → Bool) :
    Decidable (GoodEnter j s₀ x c) := by
  unfold GoodEnter; infer_instance

/-- Good-exit event on the inner `3 * L'` window of cell `j` for pattern `u` of weight `s`. -/
def GoodExit {J L' τ : ℕ} (j : Fin J) (u : Fin τ → Bool) (s : ℕ)
    (c : Fin (J * (6 * L')) → Bool) : Prop :=
  IsGoodInt L' s (trapdoorOut false (innerPat L' u) (getInner j c)) ∧
  stateAt false (innerPat L' u) (getInner j c) (Fin.last (3 * L')) = false

instance {J L' τ : ℕ} (j : Fin J) (u : Fin τ → Bool) (s : ℕ)
    (c : Fin (J * (6 * L')) → Bool) : Decidable (GoodExit j u s c) := by
  unfold GoodExit; infer_instance

/-- Failure probability of `stateAt` becoming `false` after `L'` zero-input steps is at most `(1 / 2) ^ L'`. -/
lemma prob_stateAt_true_after_zeros {L' : ℕ} (s₀ : Bool) :
    (∑ c : Fin L' → Bool,
      if stateAt s₀ (fun _ : Fin L' => false) c (Fin.last L') = true then (1 / 2 : ℝ) ^ L' else 0) ≤
    (1 / 2 : ℝ) ^ L' := by
  -- From `s₀ = false`, `stateAt` stays `false` (prob 0). From `s₀ = true`, it stays `true` only if `c`
  -- keeps emitting `false` at every step, which happens for a unique coin vector (prob `(1/2)^L'`)!
  cases s₀ with
  | false =>
    have h0 : ∀ c : Fin L' → Bool, stateAt false (fun _ : Fin L' => false) c (Fin.last L') = false := by
      intro c
      have hall : ∀ (k : ℕ) (hk : k ≤ L'), stateAt false (fun _ : Fin L' => false) c ⟨k, by omega⟩ = false := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          have h1 : (⟨k + 1, by omega⟩ : Fin (L' + 1)) = (⟨k, by omega⟩ : Fin L').succ := rfl
          rw [h1, stateAt_succ]
          have h2 : (⟨k, by omega⟩ : Fin L').castSucc = ⟨k, by omega⟩ := rfl
          rw [h2, ihk (by omega)]; cases c _ <;> rfl
      exact hall L' le_rfl
    have hsum0 : (∑ c : Fin L' → Bool,
        if stateAt false (fun _ : Fin L' => false) c (Fin.last L') = true then (1 / 2 : ℝ) ^ L' else 0) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [h0 c]; simp
    rw [hsum0]; positivity
  | true =>
    -- If `stateAt true 0^{L'} c (Fin.last L') = true`, then `c = fun _ => true` (since `trapdoorStep true false false = (true, false)`)!
    have huniq : ∀ c : Fin L' → Bool,
        stateAt true (fun _ : Fin L' => false) c (Fin.last L') = true → c = fun _ => true := by
      intro c hst
      -- First prove by induction that if `stateAt` ever hits `false`, it stays `false`!
      have hstay : ∀ (t : ℕ) (ht : t ≤ L'),
          stateAt true (fun _ : Fin L' => false) c ⟨t, by omega⟩ = false →
          ∀ (d : ℕ) (hd : t + d ≤ L'), stateAt true (fun _ : Fin L' => false) c ⟨t + d, by omega⟩ = false := by
        intro t ht htf d; induction d with
        | zero => intro _; simpa using htf
        | succ d ihd =>
          intro hd
          have h1 : (⟨t + (d + 1), by omega⟩ : Fin (L' + 1)) = (⟨t + d, by omega⟩ : Fin L').succ :=
            Fin.ext (by simp; omega)
          rw [h1, stateAt_succ]
          have h2 : (⟨t + d, by omega⟩ : Fin L').castSucc = ⟨t + d, by omega⟩ := rfl
          rw [h2, ihd (by omega)]; cases c _ <;> rfl
      funext k
      by_contra hck
      have hcf : c k = false := Bool.eq_false_iff.mpr hck
      have hnextf : stateAt true (fun _ : Fin L' => false) c ⟨k.1 + 1, by omega⟩ = false := by
        have h1 : (⟨k.1 + 1, by omega⟩ : Fin (L' + 1)) = k.succ := rfl
        rw [h1, stateAt_succ, hcf]; cases stateAt true (fun _ : Fin L' => false) c k.castSucc <;> rfl
      have hlastf := hstay (k.1 + 1) (by omega) hnextf (L' - (k.1 + 1)) (by omega)
      have heq : (⟨k.1 + 1 + (L' - (k.1 + 1)), by omega⟩ : Fin (L' + 1)) = Fin.last L' :=
        Fin.ext (by simp)
      rw [heq, hst] at hlastf; exact Bool.noConfusion hlastf
    calc (∑ c : Fin L' → Bool,
            if stateAt true (fun _ : Fin L' => false) c (Fin.last L') = true then (1 / 2 : ℝ) ^ L' else 0)
        ≤ ∑ c : Fin L' → Bool, if c = fun _ => true then (1 / 2 : ℝ) ^ L' else 0 := by
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases h : stateAt true (fun _ : Fin L' => false) c (Fin.last L') = true
          · rw [if_pos h, if_pos (huniq c h)]
          · rw [if_neg h]; split_ifs <;> positivity
      _ = (1 / 2 : ℝ) ^ L' := by simp

/-- **Coupling entropy-difference bound** for ignoring bad triggers on a single cell `j`:
For any `ν`, `src ≠ dst` (agreeing outside cell `j`), `ε ∈ (0, 1)`, and any predicate `Good` on
`(s₀, x, c)` whose failure probability given `(s₀, x)` with `getCell j x = src` is at most `p_bad`,
the coupled distribution `(Y₁, Y_good)` has `Y₁ ~ Q_nu (cellPerturb j src dst ... ν)` and
`|H(Y₁) - H(Y_good)| ≤ (6 * L' + 4) * (η * (log2 (1 / η) + 2))` whenever `η := ε * b_src * p_bad`
satisfies `0 < η ≤ 1 / 2`. -/
lemma single_cell_bad_trigger_entropy_le {J L' : ℕ}
    (j : Fin J) (src dst : Fin (6 * L') → Bool) (hne : src ≠ dst)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool)))
    (Good : Bool → (Fin (J * (6 * L')) → Bool) → (Fin (J * (6 * L')) → Bool) → Prop)
    [∀ s₀ x c, Decidable (Good s₀ x c)]
    (Good_indep_post : ∀ s₀ x c₁ c₂,
      (∀ t : Fin (J * (6 * L')), t.1 < (j.1 + 1) * (6 * L') → c₁ t = c₂ t) →
      (Good s₀ x c₁ ↔ Good s₀ x c₂))
    (p_bad : ℝ) (hp_bad_nn : 0 ≤ p_bad)
    (hbad_bound : ∀ bx : Bool × (Fin (J * (6 * L')) → Bool),
      getCell j bx.2 = src →
      (∑ c : Fin (J * (6 * L')) → Bool, if ¬ Good bx.1 bx.2 c then (1 / 2 : ℝ) ^ (J * (6 * L')) else 0) ≤ p_bad)
    (hη_pos : 0 < ε * (∑ bx : Bool × (Fin (J * (6 * L')) → Bool), if getCell j bx.2 = src then ν.pmf bx else 0) * p_bad)
    (hη_le : ε * (∑ bx : Bool × (Fin (J * (6 * L')) → Bool), if getCell j bx.2 = src then ν.pmf bx else 0) * p_bad ≤ 1 / 2) :
    let N := J * (6 * L')
    let ν' := cellPerturb j src dst hne ε hε0 hε1 ν
    let flipDist : ProbDist Bool :=
      { pmf := fun b => if b then ε else 1 - ε
        nonneg := fun b => by cases b <;> simp <;> linarith
        sum_one := by rw [Fintype.sum_bool]; simp }
    let Ω := (Bool × (Fin N → Bool)) × (Fin N → Bool) × Bool
    let P_Ω : ProbDist Ω := ν.prod ((coinDist N).prod flipDist)
    let Y₁ : Ω → (Fin N → Bool) := fun ⟨bx, c, fl⟩ =>
      if fl ∧ getCell j bx.2 = src then trapdoorOut bx.1 (replaceCell j dst bx.2) c
      else trapdoorOut bx.1 bx.2 c
    let Y_good : Ω → (Fin N → Bool) := fun ⟨bx, c, fl⟩ =>
      if fl ∧ getCell j bx.2 = src ∧ Good bx.1 bx.2 c then trapdoorOut bx.1 (replaceCell j dst bx.2) c
      else trapdoorOut bx.1 bx.2 c
    let η := ε * (∑ bx : Bool × (Fin N → Bool), if getCell j bx.2 = src then ν.pmf bx else 0) * p_bad
    (P_Ω.map (fun ω => (Y₁ ω, Y_good ω))).fst = Q_nu ν' ∧
    |shannonEntropy (Q_nu ν') - shannonEntropy (P_Ω.map Y_good)| ≤
      (6 * (L' : ℝ) + 4) * (η * (log2 (1 / η) + 2)) := by
  intro N ν' flipDist Ω P_Ω Y₁ Y_good η
  let P_cpl := P_Ω.map (fun ω => (Y₁ ω, Y_good ω))
  have probDist_eq : ∀ {α : Type} [Fintype α] {P Q : ProbDist α}, (∀ x, P.pmf x = Q.pmf x) → P = Q := by
    intro α _ P Q h; cases P; cases Q; congr; exact funext h
  -- 1. First marginal of `P_cpl` equals `Q_nu ν'`!
  have hfst : P_cpl.fst = Q_nu ν' := by
    apply probDist_eq; intro y
    have h1 : P_cpl.fst = P_Ω.map Y₁ := by
      apply probDist_eq; intro y'; unfold P_cpl ProbDist.fst ProbDist.map
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (Y_good ω)]
      · by_cases h : Y₁ ω = y' <;> simp [h]
      · intro y2 _ hne2; rw [if_neg]; intro h; exact hne2 (congrArg Prod.snd h).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, Q_nu_pmf_eq]
    unfold ProbDist.map
    simp only [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    have hrew_Ω : ∀ bx : Bool × (Fin N → Bool),
        (∑ cf : (Fin N → Bool) × Bool,
          if Y₁ (bx, cf) = y then P_Ω.pmf (bx, cf) else 0) =
        ∑ c : Fin N → Bool,
          ((if getCell j bx.2 = src ∧ trapdoorOut bx.1 (replaceCell j dst bx.2) c = y then
              ε * ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) +
           (if getCell j bx.2 = src ∧ trapdoorOut bx.1 bx.2 c = y then
              (1 - ε) * ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) +
           (if getCell j bx.2 ≠ src ∧ trapdoorOut bx.1 bx.2 c = y then
              ν.pmf bx * (1 / 2 : ℝ) ^ N else 0)) := fun bx => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_bool]
      dsimp only [P_Ω, ProbDist.prod, flipDist, Y₁]
      rw [coinDist_pmf]
      by_cases hs : getCell j bx.2 = src <;>
        by_cases h1 : trapdoorOut bx.1 (replaceCell j dst bx.2) c = y <;>
        by_cases h2 : trapdoorOut bx.1 bx.2 c = y <;>
        simp [hs, h1, h2] <;> ring
    have hrew_sum : (∑ x : Bool × (Fin N → Bool), ∑ cf : (Fin N → Bool) × Bool,
          @ite ℝ (Y₁ (x, cf) = y) (Classical.propDecidable _) (P_Ω.pmf (x, cf)) 0) =
        ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
          ((if getCell j bx.2 = src ∧ trapdoorOut bx.1 (replaceCell j dst bx.2) c = y then
              ε * ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) +
           (if getCell j bx.2 = src ∧ trapdoorOut bx.1 bx.2 c = y then
              (1 - ε) * ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) +
           (if getCell j bx.2 ≠ src ∧ trapdoorOut bx.1 bx.2 c = y then
              ν.pmf bx * (1 / 2 : ℝ) ^ N else 0)) := by
      refine Finset.sum_congr rfl fun bx _ => ?_
      rw [← hrew_Ω bx]
      refine Finset.sum_congr rfl fun cf _ => by by_cases h : Y₁ (bx, cf) = y <;> simp [h]
    rw [hrew_sum]
    -- Split the sum over `bx, c` into 3 sums and reindex the first sum by `bx ↦ (bx.1, replaceCell j dst bx.2)`!
    simp_rw [Finset.sum_add_distrib]
    have hbij : (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
          if getCell j bx.2 = src ∧ trapdoorOut bx.1 (replaceCell j dst bx.2) c = y then
            ε * ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
        ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
          if getCell j bx.2 = dst ∧ trapdoorOut bx.1 bx.2 c = y then
            ε * ν.pmf (bx.1, replaceCell j src bx.2) * (1 / 2 : ℝ) ^ N else 0 := by
      rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
      refine Finset.sum_congr rfl fun c _ => ?_
      have hA : (∑ bx : Bool × (Fin N → Bool),
            if getCell j bx.2 = src ∧ trapdoorOut bx.1 (replaceCell j dst bx.2) c = y then
              ε * ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
          ∑ bx ∈ Finset.univ.filter (fun bx : Bool × (Fin N → Bool) => getCell j bx.2 = src),
            if trapdoorOut bx.1 (replaceCell j dst bx.2) c = y then ε * ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun bx _ => by by_cases h : getCell j bx.2 = src <;> simp [h]
      have hB : (∑ bx : Bool × (Fin N → Bool),
            if getCell j bx.2 = dst ∧ trapdoorOut bx.1 bx.2 c = y then
              ε * ν.pmf (bx.1, replaceCell j src bx.2) * (1 / 2 : ℝ) ^ N else 0) =
          ∑ bx ∈ Finset.univ.filter (fun bx : Bool × (Fin N → Bool) => getCell j bx.2 = dst),
            if trapdoorOut bx.1 bx.2 c = y then ε * ν.pmf (bx.1, replaceCell j src bx.2) * (1 / 2 : ℝ) ^ N else 0 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun bx _ => by by_cases h : getCell j bx.2 = dst <;> simp [h]
      rw [hA, hB]
      refine Finset.sum_bij (fun bx _ => (bx.1, replaceCell j dst bx.2))
        (fun bx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, getCell_replaceCell_self j _ _⟩)
        (fun bx₁ h1 bx₂ h2 heq => by
          have hg1 := (Finset.mem_filter.mp h1).2
          have hg2 := (Finset.mem_filter.mp h2).2
          refine Prod.ext (Prod.mk.inj heq).1 ?_
          calc bx₁.2 = replaceCell j src (replaceCell j dst bx₁.2) := by
                rw [replaceCell_replaceCell, ← hg1, replaceCell_getCell]
            _ = replaceCell j src (replaceCell j dst bx₂.2) := by rw [(Prod.mk.inj heq).2]
            _ = bx₂.2 := by rw [replaceCell_replaceCell, ← hg2, replaceCell_getCell])
        (fun bx h => by
          have hg := (Finset.mem_filter.mp h).2
          exact ⟨(bx.1, replaceCell j src bx.2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, getCell_replaceCell_self j _ _⟩,
            Prod.ext rfl (by rw [replaceCell_replaceCell, ← hg, replaceCell_getCell])⟩)
        fun bx h => by
          have hg := (Finset.mem_filter.mp h).2
          dsimp only; rw [replaceCell_replaceCell, ← hg, replaceCell_getCell]
    rw [hbij, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bx _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [ν', cellPerturb, N]
    by_cases hs : getCell j bx.2 = src
    · have hd : getCell j bx.2 ≠ dst := fun h => hne (hs.symm.trans h)
      by_cases hy : trapdoorOut bx.1 bx.2 c = y <;> simp [hs, hd, hy, hne] <;> ring
    · by_cases hd : getCell j bx.2 = dst
      · by_cases hy : trapdoorOut bx.1 bx.2 c = y <;> simp [hs, hd, hy, hne, Ne.symm hne] <;> ring
      · by_cases hy : trapdoorOut bx.1 bx.2 c = y <;> simp [hs, hd, hy, hne] <;> ring
  -- 2. Second marginal of `P_cpl` equals `P_Ω.map Y_good`!
  have hsnd : P_cpl.snd = P_Ω.map Y_good := by
    apply probDist_eq; intro y'; unfold P_cpl ProbDist.snd ProbDist.map
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (Y₁ ω)]
    · by_cases h : Y_good ω = y' <;> simp [h]
    · intro y1 _ hne1; rw [if_neg]; intro h; exact hne1 (congrArg Prod.fst h).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hfst, ?_⟩
  -- 3. Bound `|H(Q_nu ν') - H(P_Ω.map Y_good)|` via `shannonEntropy_diff_le_of_coupling`!
  have hdiff := shannonEntropy_diff_le_of_coupling P_cpl
  rw [hfst, hsnd] at hdiff
  -- Express `Pr[P_cpl.1 t ≠ P_cpl.2 t]` in terms of `P_Ω`!
  have hneq_prob : ∀ t : Fin N,
      (∑ yy : (Fin N → Bool) × (Fin N → Bool), if yy.1 t ≠ yy.2 t then P_cpl.pmf yy else 0) =
      ∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0 := fun t => by
    unfold P_cpl ProbDist.map
    simp only [Finset.sum_filter]
    trans (∑ yy : (Fin N → Bool) × (Fin N → Bool), ∑ ω : Ω,
        if yy.1 t ≠ yy.2 t ∧ (Y₁ ω, Y_good ω) = yy then P_Ω.pmf ω else 0)
    · refine Finset.sum_congr rfl fun yy _ => ?_
      by_cases h : yy.1 t ≠ yy.2 t
      · rw [if_pos h]; refine Finset.sum_congr rfl fun ω _ => by simp [h]
      · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun ω _ => by simp [h]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (Y₁ ω, Y_good ω)]
      · simp
      · intro yy _ hne_yy; rw [if_neg]; rintro ⟨_, h⟩; exact hne_yy h.symm
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hneq_prob] at hdiff
  -- Bound `p_t := Pr[Y₁ ω t ≠ Y_good ω t]` for each `t : Fin N`!
  let base0 := j.1 * (6 * L')
  let end0 := (j.1 + 1) * (6 * L')
  have hend0_le : end0 ≤ N := Nat.mul_le_mul_right _ j.2
  have hp_pre : ∀ t : Fin N, t.1 < base0 →
      (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0) = 0 := fun t ht => by
    refine Finset.sum_eq_zero fun ⟨bx, c, fl⟩ _ => if_neg ?_
    push Not; dsimp only [Y₁, Y_good]
    have hout_eq : trapdoorOut bx.1 (replaceCell j dst bx.2) c t = trapdoorOut bx.1 bx.2 c t := by
      have hst : ∀ (k : ℕ) (hk : k ≤ t.1),
          stateAt bx.1 (replaceCell j dst bx.2) c ⟨k, by omega⟩ = stateAt bx.1 bx.2 c ⟨k, by omega⟩ := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          have h1 : (⟨k + 1, by omega⟩ : Fin (N + 1)) = (⟨k, by omega⟩ : Fin N).succ := rfl
          rw [h1, stateAt_succ, stateAt_succ]
          have h2 : (⟨k, by omega⟩ : Fin N).castSucc = ⟨k, by omega⟩ := rfl
          rw [h2, ihk (by omega)]
          have hx : replaceCell j dst bx.2 ⟨k, by omega⟩ = bx.2 ⟨k, by omega⟩ := by
            unfold replaceCell; rw [dif_neg]; dsimp only [base0] at ht; dsimp only; omega
          rw [hx]
      unfold trapdoorOut
      have h1 : t.castSucc = ⟨t.1, by omega⟩ := rfl
      rw [h1, hst t.1 le_rfl]
      have hx : replaceCell j dst bx.2 t = bx.2 t := by
        unfold replaceCell; rw [dif_neg]; dsimp only [base0] at ht; omega
      rw [hx]
    split_ifs <;> simp [hout_eq]
  have hp_cell : ∀ t : Fin N,
      (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0) ≤ η := fun t => by
    calc (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0)
        ≤ ∑ ω : Ω, if ω.2.2 = true ∧ getCell j ω.1.2 = src ∧ ¬ Good ω.1.1 ω.1.2 ω.2.1 then P_Ω.pmf ω else 0 := by
          refine Finset.sum_le_sum fun ⟨bx, c, fl⟩ _ => ?_
          by_cases hcond : fl = true ∧ getCell j bx.2 = src ∧ ¬ Good bx.1 bx.2 c
          · rw [if_pos hcond]; split_ifs; · exact le_rfl
            · exact P_Ω.nonneg _
          · rw [if_neg hcond, if_neg]
            · push Not; dsimp only [Y₁, Y_good]
              by_cases hfl : fl = true
              · by_cases hsrc : getCell j bx.2 = src
                · have hg : Good bx.1 bx.2 c := by by_contra hng; exact hcond ⟨hfl, hsrc, hng⟩
                  simp [hfl, hsrc, hg]
                · simp [hfl, hsrc]
              · simp [hfl]
      _ = ε * ∑ bx : Bool × (Fin N → Bool),
            if getCell j bx.2 = src then
              ν.pmf bx * ∑ c : Fin N → Bool, if ¬ Good bx.1 bx.2 c then (1 / 2 : ℝ) ^ N else 0
            else 0 := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun bx _ => ?_
          rw [Fintype.sum_prod_type]
          have hfl_sum : ∀ c : Fin N → Bool,
              (∑ fl : Bool, if fl = true ∧ getCell j bx.2 = src ∧ ¬ Good bx.1 bx.2 c then
                P_Ω.pmf (bx, c, fl) else 0) =
              if getCell j bx.2 = src ∧ ¬ Good bx.1 bx.2 c then
                ε * ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 := fun c => by
            rw [Fintype.sum_bool]
            dsimp only [P_Ω, ProbDist.prod, flipDist]
            rw [coinDist_pmf]
            by_cases h : getCell j bx.2 = src ∧ ¬ Good bx.1 bx.2 c <;> simp [h] <;> ring
          simp_rw [hfl_sum]
          by_cases hs : getCell j bx.2 = src
          · rw [if_pos hs, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by by_cases hg : ¬ Good bx.1 bx.2 c <;> simp [hs, hg] <;> ring
          · rw [if_neg hs, mul_zero]; exact Finset.sum_eq_zero fun c _ => by simp [hs]
      _ ≤ ε * ∑ bx : Bool × (Fin N → Bool),
            if getCell j bx.2 = src then ν.pmf bx * p_bad else 0 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun bx _ => ?_) hε0
          split_ifs with hs
          · exact mul_le_mul_of_nonneg_left (hbad_bound bx hs) (ν.nonneg bx)
          · exact le_rfl
      _ = η := by
          dsimp only [η]; rw [mul_assoc]; congr 1
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
  -- For `t ≥ end0`, use `trapdoor_out_coalesce` to get `p_t ≤ η * (1 / 2) ^ (t.1 - end0)`!
  have hp_post : ∀ t : Fin N, end0 ≤ t.1 →
      (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0) ≤ η * (1 / 2 : ℝ) ^ (t.1 - end0) := by
    intro t ht
    let nPost := N - end0
    let eC : ((Fin end0 → Bool) × (Fin nPost → Bool)) ≃ (Fin N → Bool) :=
      { toFun := fun ⟨cL, cR⟩ i => if h : i.1 < end0 then cL ⟨i.1, h⟩ else cR ⟨i.1 - end0, by omega⟩
        invFun := fun c => (fun i => c ⟨i.1, by omega⟩, fun i => c ⟨end0 + i.1, by omega⟩)
        left_inv := fun ⟨cL, cR⟩ => by
          ext i
          · dsimp only; rw [dif_pos i.2]
          · have hi := i.2; dsimp only; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun c => by
          funext i; dsimp only
          split_ifs with h
          · rfl
          · congr 1; exact Fin.ext (by dsimp only; omega) }
    calc (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0)
        ≤ ∑ bx : Bool × (Fin N → Bool),
            if getCell j bx.2 = src then
              ε * ν.pmf bx * ∑ c : Fin N → Bool,
                if ¬ Good bx.1 bx.2 c ∧
                   trapdoorOut bx.1 (replaceCell j dst bx.2) c t ≠ trapdoorOut bx.1 bx.2 c t
                then (1 / 2 : ℝ) ^ N else 0
            else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun bx _ => ?_
          rw [Fintype.sum_prod_type]
          have hfl : ∀ c : Fin N → Bool,
              (∑ fl : Bool, if Y₁ (bx, c, fl) t ≠ Y_good (bx, c, fl) t then P_Ω.pmf (bx, c, fl) else 0) ≤
              if getCell j bx.2 = src ∧ ¬ Good bx.1 bx.2 c ∧
                 trapdoorOut bx.1 (replaceCell j dst bx.2) c t ≠ trapdoorOut bx.1 bx.2 c t
              then ε * ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 := fun c => by
            rw [Fintype.sum_bool]
            dsimp only [P_Ω, ProbDist.prod, flipDist, Y₁, Y_good]
            rw [coinDist_pmf]
            by_cases hs : getCell j bx.2 = src <;>
              by_cases hg : Good bx.1 bx.2 c <;>
              by_cases hne_t : trapdoorOut bx.1 (replaceCell j dst bx.2) c t ≠ trapdoorOut bx.1 bx.2 c t <;>
              simp [hs, hg, hne_t] <;> ring_nf <;> linarith
          refine le_trans (Finset.sum_le_sum fun c _ => hfl c) ?_
          by_cases hs : getCell j bx.2 = src
          · rw [if_pos hs, Finset.mul_sum]
            refine Finset.sum_le_sum fun c _ => by
              by_cases h : ¬ Good bx.1 bx.2 c ∧ trapdoorOut bx.1 (replaceCell j dst bx.2) c t ≠ trapdoorOut bx.1 bx.2 c t <;>
                simp [hs, h] <;> ring_nf <;> exact le_rfl
          · rw [if_neg hs]; refine Finset.sum_nonpos fun c _ => by simp [hs]
      _ ≤ ∑ bx : Bool × (Fin N → Bool),
            if getCell j bx.2 = src then
              ε * ν.pmf bx * (p_bad * (1 / 2 : ℝ) ^ (t.1 - end0))
            else 0 := by
          refine Finset.sum_le_sum fun bx _ => ?_
          split_ifs with hs
          · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hε0 (ν.nonneg bx))
            -- Split `c` via `eC` into `cL` (before `end0`) and `cR` (after `end0`)!
            rw [← Fintype.sum_equiv eC _ _ (fun _ => rfl), Fintype.sum_prod_type]
            have hpowN : (1 / 2 : ℝ) ^ N = (1 / 2 : ℝ) ^ end0 * (1 / 2 : ℝ) ^ nPost := by
              rw [← pow_add, Nat.add_sub_of_le hend0_le]
            have hgood_L : ∀ (cL : Fin end0 → Bool) (cR₁ cR₂ : Fin nPost → Bool),
                Good bx.1 bx.2 (eC (cL, cR₁)) ↔ Good bx.1 bx.2 (eC (cL, cR₂)) := fun cL cR₁ cR₂ =>
              Good_indep_post bx.1 bx.2 _ _ fun i hi => by dsimp only [eC, Equiv.coe_fn_mk]; rw [dif_pos hi, dif_pos hi]
            have hst_L : ∀ (x' : Fin N → Bool) (cL : Fin end0 → Bool) (cR₁ cR₂ : Fin nPost → Bool),
                stateAt bx.1 x' (eC (cL, cR₁)) ⟨end0, by omega⟩ =
                stateAt bx.1 x' (eC (cL, cR₂)) ⟨end0, by omega⟩ := by
              intro x' cL cR₁ cR₂
              have hall : ∀ (k : ℕ) (hk : k ≤ end0),
                  stateAt bx.1 x' (eC (cL, cR₁)) ⟨k, by omega⟩ =
                  stateAt bx.1 x' (eC (cL, cR₂)) ⟨k, by omega⟩ := by
                intro k; induction k with
                | zero => intro _; rfl
                | succ k ihk =>
                  intro hk
                  have h1 : (⟨k + 1, by omega⟩ : Fin (N + 1)) = (⟨k, by omega⟩ : Fin N).succ := rfl
                  rw [h1, stateAt_succ, stateAt_succ]
                  have h2 : (⟨k, by omega⟩ : Fin N).castSucc = ⟨k, by omega⟩ := rfl
                  rw [h2, ihk (by omega)]
                  have hc : eC (cL, cR₁) ⟨k, by omega⟩ = eC (cL, cR₂) ⟨k, by omega⟩ := by
                    dsimp only [eC, Equiv.coe_fn_mk]; rw [dif_pos (by omega), dif_pos (by omega)]
                  rw [hc]
              exact hall end0 le_rfl
            let cR0 : Fin nPost → Bool := fun _ => false
            calc (∑ cL : Fin end0 → Bool, ∑ cR : Fin nPost → Bool,
                    if ¬ Good bx.1 bx.2 (eC (cL, cR)) ∧
                       trapdoorOut bx.1 (replaceCell j dst bx.2) (eC (cL, cR)) t ≠
                         trapdoorOut bx.1 bx.2 (eC (cL, cR)) t
                    then (1 / 2 : ℝ) ^ N else 0)
                ≤ ∑ cL : Fin end0 → Bool,
                    if ¬ Good bx.1 bx.2 (eC (cL, cR0)) then
                      (1 / 2 : ℝ) ^ end0 * (1 / 2 : ℝ) ^ (t.1 - end0)
                    else 0 := by
                  refine Finset.sum_le_sum fun cL _ => ?_
                  by_cases hng : ¬ Good bx.1 bx.2 (eC (cL, cR0))
                  · rw [if_pos hng]
                    let s₁ := stateAt bx.1 (replaceCell j dst bx.2) (eC (cL, cR0)) ⟨end0, by omega⟩
                    let s₂ := stateAt bx.1 bx.2 (eC (cL, cR0)) ⟨end0, by omega⟩
                    let xR : Fin nPost → Bool := fun i => bx.2 ⟨end0 + i.1, by omega⟩
                    have hxR_eq : (fun i : Fin nPost => replaceCell j dst bx.2 ⟨end0 + i.1, by omega⟩) = xR := by
                      funext i; dsimp only [xR, replaceCell]; rw [dif_neg]; dsimp only [end0]; omega
                    have hcoal := trapdoor_out_coalesce s₁ s₂ xR ⟨t.1 - end0, by omega⟩
                    simp only [coinDist_pmf] at hcoal
                    have hsum_cR : (∑ cR : Fin nPost → Bool,
                          if ¬ Good bx.1 bx.2 (eC (cL, cR)) ∧
                             trapdoorOut bx.1 (replaceCell j dst bx.2) (eC (cL, cR)) t ≠
                               trapdoorOut bx.1 bx.2 (eC (cL, cR)) t
                          then (1 / 2 : ℝ) ^ N else 0) =
                        (1 / 2 : ℝ) ^ end0 * ∑ cR : Fin nPost → Bool,
                          if trapdoorOut s₁ xR cR ⟨t.1 - end0, by omega⟩ ≠
                             trapdoorOut s₂ xR cR ⟨t.1 - end0, by omega⟩
                          then (1 / 2 : ℝ) ^ nPost else 0 := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun cR _ => ?_
                      have hng' : ¬ Good bx.1 bx.2 (eC (cL, cR)) := fun h => hng ((hgood_L cL cR cR0).mp h)
                      have hwin1 : trapdoorOut bx.1 (replaceCell j dst bx.2) (eC (cL, cR)) t =
                          trapdoorOut s₁ xR cR ⟨t.1 - end0, by omega⟩ := by
                        have h := trapdoorOut_window bx.1 (replaceCell j dst bx.2) (eC (cL, cR)) end0 nPost
                          (by omega) ⟨t.1 - end0, by omega⟩
                        have ht_eq : (⟨end0 + (t.1 - end0), by omega⟩ : Fin N) = t := Fin.ext (by dsimp only; omega)
                        rw [ht_eq, hst_L _ cL cR cR0, hxR_eq] at h
                        have hcR_eq : (fun i : Fin nPost => eC (cL, cR) ⟨end0 + i.1, by omega⟩) = cR := by
                          funext i; dsimp only [eC, Equiv.coe_fn_mk]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
                        rwa [hcR_eq] at h
                      have hwin2 : trapdoorOut bx.1 bx.2 (eC (cL, cR)) t =
                          trapdoorOut s₂ xR cR ⟨t.1 - end0, by omega⟩ := by
                        have h := trapdoorOut_window bx.1 bx.2 (eC (cL, cR)) end0 nPost
                          (by omega) ⟨t.1 - end0, by omega⟩
                        have ht_eq : (⟨end0 + (t.1 - end0), by omega⟩ : Fin N) = t := Fin.ext (by dsimp only; omega)
                        rw [ht_eq, hst_L _ cL cR cR0] at h
                        have hcR_eq : (fun i : Fin nPost => eC (cL, cR) ⟨end0 + i.1, by omega⟩) = cR := by
                          funext i; dsimp only [eC, Equiv.coe_fn_mk]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
                        rwa [hcR_eq] at h
                      rw [hpowN, hwin1, hwin2]
                      by_cases hne_out : trapdoorOut s₁ xR cR ⟨t.1 - end0, by omega⟩ ≠
                          trapdoorOut s₂ xR cR ⟨t.1 - end0, by omega⟩
                      · rw [if_pos ⟨hng', hne_out⟩, if_pos hne_out]
                      · rw [if_neg (fun h => hne_out h.2), if_neg hne_out, mul_zero]
                    rw [hsum_cR]
                    exact mul_le_mul_of_nonneg_left hcoal (by positivity)
                  · rw [if_neg hng]
                    refine Finset.sum_nonpos fun cR _ => ?_
                    have hg' : Good bx.1 bx.2 (eC (cL, cR)) := (hgood_L cL cR0 cR).mp (not_not.mp hng)
                    rw [if_neg (fun h => h.1 hg')]
              _ = (∑ c : Fin N → Bool, if ¬ Good bx.1 bx.2 c then (1 / 2 : ℝ) ^ N else 0) *
                    (1 / 2 : ℝ) ^ (t.1 - end0) := by
                  rw [← Fintype.sum_equiv eC _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun cL _ => ?_
                  by_cases hng : ¬ Good bx.1 bx.2 (eC (cL, cR0))
                  · rw [if_pos hng]
                    have hconst : (∑ cR : Fin nPost → Bool,
                          if ¬ Good bx.1 bx.2 (eC (cL, cR)) then (1 / 2 : ℝ) ^ N else 0) =
                        (2 : ℝ) ^ nPost * (1 / 2 : ℝ) ^ N := by
                      trans (∑ _cR : Fin nPost → Bool, (1 / 2 : ℝ) ^ N)
                      · refine Finset.sum_congr rfl fun cR _ =>
                          if_pos (fun h => hng ((hgood_L cL cR cR0).mp h))
                      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                    rw [hconst, hpowN]
                    have h2 : (2 : ℝ) ^ nPost * (1 / 2 : ℝ) ^ nPost = 1 := by rw [← mul_pow]; norm_num
                    calc (1 / 2 : ℝ) ^ end0 * (1 / 2 : ℝ) ^ (t.1 - end0)
                        = ((2 : ℝ) ^ nPost * (1 / 2 : ℝ) ^ nPost) * ((1 / 2 : ℝ) ^ end0 * (1 / 2 : ℝ) ^ (t.1 - end0)) := by rw [h2, one_mul]
                      _ = (2 : ℝ) ^ nPost * ((1 / 2 : ℝ) ^ end0 * (1 / 2 : ℝ) ^ nPost) * (1 / 2 : ℝ) ^ (t.1 - end0) := by ring
                  · rw [if_neg hng, Finset.sum_eq_zero, zero_mul]
                    intro cR _
                    exact if_neg (fun h => h ((hgood_L cL cR0 cR).mp (not_not.mp hng)))
              _ ≤ p_bad * (1 / 2 : ℝ) ^ (t.1 - end0) :=
                  mul_le_mul_of_nonneg_right (hbad_bound bx hs) (by positivity)
          · exact le_rfl
      _ = η * (1 / 2 : ℝ) ^ (t.1 - end0) := by
          dsimp only [η]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
  -- 4. Sum `binaryEntropy (p_t)` over `t : Fin N` using `binaryEntropy_le_linear_log` + `sum_geom_linear_le`!
  have hbe_bound : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → 0 < q → q ≤ 1 / 2 →
      binaryEntropy p ≤ q * (log2 (1 / q) + 2) := by
    intro p q hp hpq hq0 hq1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1q_ge2 : (2 : ℝ) ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
    have hlog1q_ge1 : 1 ≤ log2 (1 / q) := by
      unfold log2; rw [le_div_iff₀ hlog2_pos, one_mul]
      exact Real.log_le_log (by norm_num) h1q_ge2
    rcases eq_or_lt_of_le hp with rfl | hp0
    · have h0 : binaryEntropy 0 = 0 := by unfold binaryEntropy negPLogP; simp [log2, Real.log_one]
      rw [h0]; nlinarith
    · have hlin := binaryEntropy_le_linear_log hp0 (le_trans hpq hq1)
      have hlog_qp : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [one_div, Real.log_inv] at h; linarith
      have hdiv_le : p * log2 (q / p) ≤ 2 * (q - p) := by
        unfold log2
        have h1 : p * (Real.log (q / p) / Real.log 2) ≤ p * ((q / p - 1) / Real.log 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_qp (le_of_lt hlog2_pos)) (le_of_lt hp0)
        have h2 : p * ((q / p - 1) / Real.log 2) = (q - p) / Real.log 2 := by field_simp [ne_of_gt hp0]
        have h3 : (q - p) / Real.log 2 ≤ (q - p) / (1 / 2) :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog2_ge
        linarith
      have hsplit : p * log2 (1 / p) = p * log2 (1 / q) + p * log2 (q / p) := by
        unfold log2
        have hmul : (1 / p : ℝ) = (1 / q) * (q / p) := by field_simp [ne_of_gt hp0, ne_of_gt hq0]
        rw [hmul, Real.log_mul (by positivity) (by positivity)]; ring
      have hneg : log2 (1 / p) = -log2 p := by unfold log2; rw [one_div, Real.log_inv, neg_div]
      nlinarith
  have hsum_be : (∑ t : Fin N, binaryEntropy (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0)) ≤
      (6 * (L' : ℝ) + 4) * (η * (log2 (1 / η) + 2)) := by
    have hsplit : (∑ t : Fin N, binaryEntropy (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0)) =
        (∑ t ∈ Finset.univ.filter (fun t : Fin N => base0 ≤ t.1 ∧ t.1 < end0),
          binaryEntropy (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0)) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin N => end0 ≤ t.1),
          binaryEntropy (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0)) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hbase_le : base0 ≤ end0 := by dsimp only [base0, end0]; nlinarith
      by_cases h1 : t.1 < base0
      · rw [if_neg (by omega), if_neg (by omega), add_zero, hp_pre t h1]
        unfold binaryEntropy negPLogP; simp [log2, Real.log_one]
      · by_cases h2 : t.1 < end0
        · rw [if_pos ⟨by omega, h2⟩, if_neg (by omega), add_zero]
        · rw [if_neg (by omega), if_pos (by omega), zero_add]
    rw [hsplit]
    have hpart1 : (∑ t ∈ Finset.univ.filter (fun t : Fin N => base0 ≤ t.1 ∧ t.1 < end0),
          binaryEntropy (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0)) ≤
        (6 * (L' : ℝ)) * (η * (log2 (1 / η) + 2)) := by
      calc (∑ t ∈ Finset.univ.filter (fun t : Fin N => base0 ≤ t.1 ∧ t.1 < end0),
              binaryEntropy (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0))
          ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin N => base0 ≤ t.1 ∧ t.1 < end0),
              η * (log2 (1 / η) + 2) := by
            refine Finset.sum_le_sum fun t _ => hbe_bound ?_ (hp_cell t) hη_pos hη_le
            exact Finset.sum_nonneg fun ω _ => by split_ifs; · exact P_Ω.nonneg _
                                                  · exact le_rfl
        _ = ((Finset.univ.filter (fun t : Fin N => base0 ≤ t.1 ∧ t.1 < end0)).card : ℝ) *
              (η * (log2 (1 / η) + 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * (L' : ℝ)) * (η * (log2 (1 / η) + 2)) := by
            have hcard : (Finset.univ.filter (fun t : Fin N => base0 ≤ t.1 ∧ t.1 < end0)).card ≤ 6 * L' := by
              have hbij : (Finset.univ.filter (fun t : Fin N => base0 ≤ t.1 ∧ t.1 < end0)).card =
                  (Finset.univ : Finset (Fin (6 * L'))).card :=
                Finset.card_bij (fun t ht => (⟨t.1 - base0, by
                    have h := (Finset.mem_filter.mp ht).2
                    have : end0 = base0 + 6 * L' := by dsimp only [base0, end0]; ring
                    omega⟩ : Fin (6 * L')))
                  (fun _ _ => Finset.mem_univ _)
                  (fun t1 h1 t2 h2 heq => Fin.ext (by
                    have := (Finset.mem_filter.mp h1).2
                    have := (Finset.mem_filter.mp h2).2
                    have := congrArg Fin.val heq; dsimp only at this; omega))
                  (fun k _ => ⟨⟨base0 + k.1, by
                    have : end0 = base0 + 6 * L' := by dsimp only [base0, end0]; ring
                    omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by
                      have : end0 = base0 + 6 * L' := by dsimp only [base0, end0]; ring
                      dsimp only; omega⟩,
                    Fin.ext (by dsimp only; omega)⟩)
              rw [hbij, Finset.card_univ, Fintype.card_fin]
            have hnn : 0 ≤ η * (log2 (1 / η) + 2) := by
              have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
              have h1 : 1 ≤ log2 (1 / η) := by
                unfold log2; rw [le_div_iff₀ hlog2_pos, one_mul]
                exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη_pos]; linarith)
              nlinarith
            refine mul_le_mul_of_nonneg_right ?_ hnn
            exact_mod_cast hcard
    have hpart2 : (∑ t ∈ Finset.univ.filter (fun t : Fin N => end0 ≤ t.1),
          binaryEntropy (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0)) ≤
        4 * (η * (log2 (1 / η) + 2)) := by
      have hreidx : (∑ t ∈ Finset.univ.filter (fun t : Fin N => end0 ≤ t.1),
            binaryEntropy (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0)) ≤
          ∑ k ∈ Finset.range (N - end0),
            (η * (1 / 2 : ℝ) ^ k) * (log2 (1 / (η * (1 / 2 : ℝ) ^ k)) + 2) := by
        have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin N => end0 ≤ t.1),
              binaryEntropy (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0)) =
            ∑ k ∈ Finset.range (N - end0),
              if hk : k < N - end0 then
                binaryEntropy (∑ ω : Ω, if Y₁ ω ⟨end0 + k, by omega⟩ ≠ Y_good ω ⟨end0 + k, by omega⟩ then P_Ω.pmf ω else 0)
              else 0 := by
          refine Finset.sum_bij (fun t _ => t.1 - end0)
            (fun t ht => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht).2; have := t.2; omega))
            (fun t1 h1 t2 h2 heq => Fin.ext (by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
            (fun k hk => ⟨⟨end0 + k, by have := Finset.mem_range.mp hk; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩)
            fun t ht => by
              have h1 := (Finset.mem_filter.mp ht).2
              have ht2 := t.2
              rw [dif_pos (by omega)]
              have hteq : (⟨end0 + (t.1 - end0), by omega⟩ : Fin N) = t := Fin.ext (by dsimp only; omega)
              simp_rw [hteq]
        rw [hbij]
        refine Finset.sum_le_sum fun k hk => ?_
        have hklt : k < N - end0 := Finset.mem_range.mp hk
        rw [dif_pos hklt]
        have htk : end0 ≤ (⟨end0 + k, by omega⟩ : Fin N).1 := by dsimp only; omega
        have hpt := hp_post ⟨end0 + k, by omega⟩ htk
        have hsub : (⟨end0 + k, by omega⟩ : Fin N).1 - end0 = k := by dsimp only; omega
        rw [hsub] at hpt
        have hq_pos : 0 < η * (1 / 2 : ℝ) ^ k := mul_pos hη_pos (by positivity)
        have hq_le : η * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
          calc η * (1 / 2 : ℝ) ^ k ≤ η * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (le_of_lt hη_pos)
            _ = η := mul_one _
            _ ≤ 1 / 2 := hη_le
        refine hbe_bound ?_ hpt hq_pos hq_le
        exact Finset.sum_nonneg fun ω _ => by split_ifs; · exact P_Ω.nonneg _
                                              · exact le_rfl
      have hlog_step : ∀ k : ℕ,
          (η * (1 / 2 : ℝ) ^ k) * (log2 (1 / (η * (1 / 2 : ℝ) ^ k)) + 2) =
          η * ((1 / 2 : ℝ) ^ k * ((log2 (1 / η) + 2) + (k : ℝ))) := fun k => by
        have h1 : log2 (1 / (η * (1 / 2 : ℝ) ^ k)) = log2 (1 / η) + (k : ℝ) := by
          unfold log2
          have h2k : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
          have heq : 1 / (η * (1 / 2 : ℝ) ^ k) = (1 / η) * (2 : ℝ) ^ k := by
            rw [div_eq_iff (by positivity : η * (1 / 2 : ℝ) ^ k ≠ 0)]
            calc 1 = (1 / η * η) * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) := by rw [one_div_mul_cancel (ne_of_gt hη_pos), h2k, mul_one]
              _ = (1 / η) * (2 : ℝ) ^ k * (η * (1 / 2 : ℝ) ^ k) := by ring
          rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow, add_div,
              mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
        rw [h1]; ring
      have hgeom := sum_geom_linear_le (N - end0) (log2 (1 / η) + 2) (by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h1 : 1 ≤ log2 (1 / η) := by
          unfold log2; rw [le_div_iff₀ hlog2_pos, one_mul]
          exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη_pos]; linarith)
        linarith)
      calc (∑ t ∈ Finset.univ.filter (fun t : Fin N => end0 ≤ t.1),
              binaryEntropy (∑ ω : Ω, if Y₁ ω t ≠ Y_good ω t then P_Ω.pmf ω else 0))
          ≤ ∑ k ∈ Finset.range (N - end0), η * ((1 / 2 : ℝ) ^ k * ((log2 (1 / η) + 2) + (k : ℝ))) := by
            simpa only [hlog_step] using hreidx
        _ = η * ∑ k ∈ Finset.range (N - end0), (1 / 2 : ℝ) ^ k * ((log2 (1 / η) + 2) + (k : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ η * (2 * (log2 (1 / η) + 2) + 2) := mul_le_mul_of_nonneg_left hgeom (le_of_lt hη_pos)
        _ ≤ 4 * (η * (log2 (1 / η) + 2)) := by
            have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have h1 : 1 ≤ log2 (1 / η) := by
              unfold log2; rw [le_div_iff₀ hlog2_pos, one_mul]
              exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη_pos]; linarith)
            nlinarith
    linarith
  exact le_trans hdiff hsum_be

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket