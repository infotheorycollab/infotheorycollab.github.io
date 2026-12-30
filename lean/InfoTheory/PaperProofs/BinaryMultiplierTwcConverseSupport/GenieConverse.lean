/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.BinaryTension
import InfoTheory.Bridge.CoverThomas

/-!
# Lemma 1: Input-History Genie Converse for Blackwell's Binary Multiplying Channel

This file proves **Lemma 1 (`lem:genie_converse`)**:
`twcCapacityRegion binaryMultiplyingChannel ⊆ closure R_genie`.

Every adaptive blocklength-`n` code on the deterministic BMC induces a unique deterministic
transcript `(X₁^n, X₂^n, Y^n)` for each message pair `(m₁, m₂)`. Conditioning on the
input-output history `U_i = (X₂^{i-1}, Y^{i-1})` cuts a rectangle in `Fin M₁ × Fin M₂`, so
`W₁ ⊥ W₂ | U_i` and hence `X_{1,i} ⊥ X_{2,i} | U_i`. Combining Fano's inequality, the chain
rule, and time-sharing `Q ~ Unif(Fin n)` yields all four inequalities of `R_genie` up to
vanishing `δ_n → 0`.
-/

namespace InfoTheory.PaperProofs.BinaryMultiplierTwcConverse

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### Section 1: Conditional Entropy Toolkit for Finite Random Variables -/

/-- Adding a deterministic function `f a` does not change Shannon entropy. -/
lemma shannonEntropy_map_det {A B : Type*} [Fintype A] [Fintype B]
    (D : ProbDist A) (f : A → B) :
    shannonEntropy (D.map (fun a => (a, f a))) = shannonEntropy D := by
  classical
  rw [entropy_eq_entropy_nat_div_log2_top, entropy_eq_entropy_nat_div_log2_top]
  congr 1; unfold shannonEntropyNat; simp only [ProbDist.map]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    have h0 : ∑ a' : A, (if (a', f a') = (a, b) then D.pmf a' else 0) = 0 :=
      Finset.sum_eq_zero fun a' _ => by
        simp only [Prod.mk.injEq, ite_eq_right_iff]
        rintro ⟨rfl, hfa⟩; exact absurd hfa.symm hb
    rw [← Real.negMulLog_zero]; congr 1; convert h0; exact Real.negMulLog_zero
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Binary entropy is nonnegative on `[0, 1]`. -/
lemma binaryEntropy_nonneg_unit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropy p := by
  unfold binaryEntropy negPLogP log2
  have h1 : 0 ≤ (if p ≤ 0 then 0 else -p * (Real.log p / Real.log 2)) := by
    split_ifs with h
    · exact le_rfl
    · push Not at h
      have hlog : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (div_nonpos_of_nonpos_of_nonneg hlog hl2.le)
  have h2 : 0 ≤ (if 1 - p ≤ 0 then 0 else -(1 - p) * (Real.log (1 - p) / Real.log 2)) := by
    split_ifs with h
    · exact le_rfl
    · push Not at h
      have hlog : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (div_nonpos_of_nonpos_of_nonneg hlog hl2.le)
  linarith

/-- Conditioning reduces conditional entropy: if `Z = φ(Y)`, then `H(X | Y) ≤ H(X | Z)`. -/
lemma condEntropy_map_le_of_factor {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (φ : β → γ) :
    condEntropy (P.map (fun ω => (X ω, Y ω))) ≤
      condEntropy (P.map (fun ω => (X ω, φ (Y ω)))) := by
  have hnn := condMutualInfo_nonneg (P.map (fun ω => (X ω, Y ω, φ (Y ω))))
  dsimp only [condMutualInfo, condEntropy, jointEntropy] at hnn ⊢
  simp only [probDist_map_comp] at hnn
  have h1 : P.map ((fun t : α × β × γ => (t.1, t.2.2)) ∘ fun ω => (X ω, Y ω, φ (Y ω))) =
      P.map (fun ω => (X ω, φ (Y ω))) := rfl
  have h2 : shannonEntropy (P.map ((fun t : α × β × γ => (t.2.1, t.2.2)) ∘ fun ω => (X ω, Y ω, φ (Y ω)))) =
      shannonEntropy (P.map Y) := by
    have : P.map ((fun t : α × β × γ => (t.2.1, t.2.2)) ∘ fun ω => (X ω, Y ω, φ (Y ω))) =
        (P.map Y).map (fun b => (b, φ b)) := by rw [probDist_map_comp]; rfl
    rw [this, shannonEntropy_map_det]
  have h3 : shannonEntropy (P.map (fun ω => (X ω, Y ω, φ (Y ω)))) =
      shannonEntropy (P.map (fun ω => (X ω, Y ω))) := by
    let e : (α × β) × γ ≃ α × β × γ := Equiv.prodAssoc α β γ
    have : P.map (fun ω => (X ω, Y ω, φ (Y ω))) =
        ((P.map (fun ω => (X ω, Y ω))).map (fun ab => (ab, φ ab.2))).map e := by
      rw [probDist_map_comp, probDist_map_comp]; rfl
    rw [this, shannonEntropy_map_equiv e, shannonEntropy_map_det]
  have h4 : P.map ((fun t : α × β × γ => t.2.2) ∘ fun ω => (X ω, Y ω, φ (Y ω))) =
      P.map (fun ω => φ (Y ω)) := rfl
  have hsnd1 : (P.map (fun ω => (X ω, Y ω))).snd = P.map Y := by
    apply probDist_ext; intro b
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (X ω)]
    · split_ifs with h1 h2 <;> simp_all
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsnd2 : (P.map (fun ω => (X ω, φ (Y ω)))).snd = P.map (fun ω => φ (Y ω)) := by
    apply probDist_ext; intro c
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (X ω)]
    · split_ifs with h1 h2 <;> simp_all
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, h3, h4] at hnn
  rw [hsnd1, hsnd2]
  linarith

/-- Adding a deterministic function `φ(X, Y)` to the first argument does not change `H(X | Y)`. -/
lemma condEntropy_map_det_fst {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (φ : α → β → γ) :
    condEntropy (P.map (fun ω => ((X ω, φ (X ω) (Y ω)), Y ω))) =
      condEntropy (P.map (fun ω => (X ω, Y ω))) := by
  dsimp only [condEntropy, jointEntropy]
  have h1 : shannonEntropy (P.map (fun ω => ((X ω, φ (X ω) (Y ω)), Y ω))) =
      shannonEntropy (P.map (fun ω => (X ω, Y ω))) := by
    let e : (α × β) × γ ≃ (α × γ) × β :=
      { toFun := fun t => ((t.1.1, t.2), t.1.2)
        invFun := fun t => ((t.1.1, t.2), t.1.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have : P.map (fun ω => ((X ω, φ (X ω) (Y ω)), Y ω)) =
        ((P.map (fun ω => (X ω, Y ω))).map (fun ab => (ab, φ ab.1 ab.2))).map e := by
      rw [probDist_map_comp, probDist_map_comp]; rfl
    rw [this, shannonEntropy_map_equiv e, shannonEntropy_map_det]
  have hsnd1 : (P.map (fun ω => ((X ω, φ (X ω) (Y ω)), Y ω))).snd = P.map Y := by
    apply probDist_ext; intro b
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (X ω, φ (X ω) (Y ω))]
    · split_ifs with h1 h2 <;> simp_all
    · intro ac _ hac; simp [Ne.symm hac]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsnd2 : (P.map (fun ω => (X ω, Y ω))).snd = P.map Y := by
    apply probDist_ext; intro b
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (X ω)]
    · split_ifs with h1 h2 <;> simp_all
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, hsnd1, hsnd2]

/-- Chain rule for conditional entropy of a sequence `X : Ω → Fin n → α` given `Z : Ω → β`:
`H(X^n | Z) = ∑ i : Fin n, H(X_i | X^{<i}, Z)`. -/
lemma condEntropy_seq_chain_rule {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (P : ProbDist Ω) (Z : Ω → β) :
    ∀ (n : ℕ) (X : Ω → Fin n → α),
      condEntropy (P.map (fun ω => (X ω, Z ω))) =
        ∑ i : Fin n,
          condEntropy (P.map (fun ω => (X ω i, (fun j : Fin i.1 => X ω ⟨j.1, Nat.lt_trans j.2 i.2⟩, Z ω)))) := by
  intro n
  induction n with
  | zero =>
    intro X
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    dsimp only [condEntropy, jointEntropy]
    have heq : shannonEntropy (P.map (fun ω => (X ω, Z ω))) = shannonEntropy (P.map Z) := by
      let e : (Fin 0 → α) × β ≃ β :=
        { toFun := Prod.snd
          invFun := fun b => (Fin.elim0, b)
          left_inv := fun ⟨f, b⟩ => by ext i; exact i.elim0; rfl
          right_inv := fun _ => rfl }
      have : P.map Z = (P.map (fun ω => (X ω, Z ω))).map e := by rw [probDist_map_comp]; rfl
      rw [this, shannonEntropy_map_equiv e]
    have hsnd : (P.map (fun ω => (X ω, Z ω))).snd = P.map Z := by
      apply probDist_ext; intro b
      simp only [ProbDist.snd, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (X ω)]
      · split_ifs with h1 h2 <;> simp_all
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq, hsnd, sub_self]
  | succ m ih =>
    intro X
    rw [Fin.sum_univ_castSucc]
    let Xinit : Ω → Fin m → α := fun ω i => X ω i.castSucc
    let Xlast : Ω → α := fun ω => X ω (Fin.last m)
    -- Step 1: `H(X^{m+1} | Z) = H(X^m | Z) + H(X_m | X^m, Z)`
    have hsplit : condEntropy (P.map (fun ω => (X ω, Z ω))) =
        condEntropy (P.map (fun ω => (Xinit ω, Z ω))) +
        condEntropy (P.map (fun ω => (Xlast ω, (Xinit ω, Z ω)))) := by
      dsimp only [condEntropy, jointEntropy]
      let e : (Fin (m + 1) → α) × β ≃ α × (Fin m → α) × β :=
        { toFun := fun t => (t.1 (Fin.last m), (fun i => t.1 i.castSucc, t.2))
          invFun := fun t => (Fin.snoc t.2.1 t.1, t.2.2)
          left_inv := fun ⟨f, b⟩ => by
            apply Prod.ext
            · funext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp [Fin.snoc_last]
              · simp [Fin.snoc_castSucc]
            · rfl
          right_inv := fun ⟨a, f, b⟩ => by
            apply Prod.ext
            · simp [Fin.snoc_last]
            · apply Prod.ext
              · funext i; simp [Fin.snoc_castSucc]
              · rfl }
      have h1 : shannonEntropy (P.map (fun ω => (X ω, Z ω))) =
          shannonEntropy (P.map (fun ω => (Xlast ω, (Xinit ω, Z ω)))) := by
        have : P.map (fun ω => (Xlast ω, (Xinit ω, Z ω))) = (P.map (fun ω => (X ω, Z ω))).map e := by
          rw [probDist_map_comp]; rfl
        rw [this, shannonEntropy_map_equiv e]
      have hsnd_all : (P.map (fun ω => (X ω, Z ω))).snd = P.map Z := by
        apply probDist_ext; intro b
        simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (X ω)]
        · split_ifs with h1 h2 <;> simp_all
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsnd_init : (P.map (fun ω => (Xinit ω, Z ω))).snd = P.map Z := by
        apply probDist_ext; intro b
        simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (Xinit ω)]
        · split_ifs with h1 h2 <;> simp_all
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsnd_last : (P.map (fun ω => (Xlast ω, (Xinit ω, Z ω)))).snd =
          P.map (fun ω => (Xinit ω, Z ω)) := by
        apply probDist_ext; intro fb
        simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (Xlast ω)]
        · split_ifs with h1 h2 <;> simp_all
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, hsnd_all, hsnd_init, hsnd_last]; ring
    rw [hsplit, ih Xinit]
    rfl

/-- Conditional entropy of a `Bool` variable `X` given `U` equals `∑_u P(U = u) h(P(X = true | U = u))`. -/
lemma condEntropy_bool_eq_expect_binaryEntropy {Ω U : Type*} [Fintype Ω] [Fintype U]
    (P : ProbDist Ω) (X : Ω → Bool) (Ufn : Ω → U) :
    let w : U → ℝ := fun u => (P.map Ufn).pmf u
    let p : U → ℝ := fun u =>
      if w u = 0 then 0 else ((P.map (fun ω => (X ω, Ufn ω))).pmf (true, u)) / w u
    condEntropy (P.map (fun ω => (X ω, Ufn ω))) = ∑ u : U, w u * binaryEntropy (p u) := by
  intro w p
  dsimp only [condEntropy, jointEntropy]
  have hsnd : (P.map (fun ω => (X ω, Ufn ω))).snd = P.map Ufn := by
    apply probDist_ext; intro u
    simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (X ω)]
    · split_ifs with h1 h2 <;> simp_all
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsnd, entropy_eq_entropy_nat_div_log2_top, entropy_eq_entropy_nat_div_log2_top]
  rw [← sub_div]
  let J := P.map (fun ω => (X ω, Ufn ω))
  have hsum_b : ∀ u : U, J.pmf (true, u) + J.pmf (false, u) = w u := fun u => by
    have : w u = J.snd.pmf u := by rw [hsnd]
    rw [this]; simp [ProbDist.snd, Fintype.sum_bool]
  have hdiff : shannonEntropyNat J - shannonEntropyNat (P.map Ufn) =
      ∑ u : U, w u * (Real.negMulLog (p u) + Real.negMulLog (1 - p u)) := by
    unfold shannonEntropyNat
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_bool]
    have hw0 : 0 ≤ w u := (P.map Ufn).nonneg u
    by_cases hwu : w u = 0
    · have ht0 : J.pmf (true, u) = 0 := by linarith [hsum_b u, J.nonneg (true, u), J.nonneg (false, u)]
      have hf0 : J.pmf (false, u) = 0 := by linarith [hsum_b u, J.nonneg (true, u), J.nonneg (false, u)]
      change Real.negMulLog (J.pmf (true, u)) + Real.negMulLog (J.pmf (false, u)) - Real.negMulLog (w u) = _
      rw [hwu, ht0, hf0]; simp
    · have hwpos : 0 < w u := lt_of_le_of_ne hw0 (Ne.symm hwu)
      have hp_eq : p u = J.pmf (true, u) / w u := by dsimp only [p]; simp [hwu, J]
      have hp0 : 0 ≤ p u := by rw [hp_eq]; exact div_nonneg (J.nonneg _) hwpos.le
      have hp1 : p u ≤ 1 := by
        rw [hp_eq, div_le_one hwpos]; linarith [hsum_b u, J.nonneg (false, u)]
      have h1p : 1 - p u = J.pmf (false, u) / w u := by
        rw [hp_eq]; field_simp [hwpos.ne']; linarith [hsum_b u]
      have ht : J.pmf (true, u) = w u * p u := by rw [hp_eq, mul_div_cancel₀ _ hwpos.ne']
      have hf : J.pmf (false, u) = w u * (1 - p u) := by rw [h1p, mul_div_cancel₀ _ hwpos.ne']
      change Real.negMulLog (J.pmf (true, u)) + Real.negMulLog (J.pmf (false, u)) - Real.negMulLog (w u) = _
      rw [ht, hf, negMulLog_mul_of_nonneg hwpos.le hp0,
        negMulLog_mul_of_nonneg hwpos.le (sub_nonneg.mpr hp1)]
      ring
  rw [hdiff, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hbe : binaryEntropy (p u) = (Real.negMulLog (p u) + Real.negMulLog (1 - p u)) / Real.log 2 := by
    have hp0 : 0 ≤ p u := by
      dsimp only [p]; split_ifs
      · exact le_rfl
      · exact div_nonneg ((P.map _).nonneg _) ((P.map Ufn).nonneg u)
    have hp1 : p u ≤ 1 := by
      dsimp only [p]; split_ifs with hwu
      · exact zero_le_one
      · have hwpos : 0 < w u := lt_of_le_of_ne ((P.map Ufn).nonneg u) (Ne.symm hwu)
        rw [div_le_one hwpos]; linarith [hsum_b u, J.nonneg (false, u)]
    unfold binaryEntropy negPLogP log2 Real.negMulLog
    by_cases h0 : p u = 0
    · simp [h0]
    · by_cases h1 : p u = 1
      · simp [h1]
      · have hp0' : 0 < p u := lt_of_le_of_ne hp0 (Ne.symm h0)
        have hp1' : 0 < 1 - p u := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
        simp only [not_le.mpr hp0', not_le.mpr hp1', ↓reduceIte]
        ring
  rw [hbe]; ring

/-- Conditional entropy of `Y = X₁ && X₂` given `(X₂, U)` equals `∑_u P(U = u) * P(X₂ = true | U = u) * h(P(X₁ = false | X₂ = true, U = u))`. -/
lemma condEntropy_bmc_given_X2U {Ω U : Type*} [Fintype Ω] [Fintype U]
    (P : ProbDist Ω) (X₁ X₂ : Ω → Bool) (Ufn : Ω → U) :
    let w : U → ℝ := fun u => (P.map Ufn).pmf u
    let p11 : U → ℝ := fun u => (P.map (fun ω => (X₁ ω, X₂ ω, Ufn ω))).pmf (true, true, u)
    let p01 : U → ℝ := fun u => (P.map (fun ω => (X₁ ω, X₂ ω, Ufn ω))).pmf (false, true, u)
    let p2 : U → ℝ := fun u => p11 u + p01 u
    condEntropy (P.map (fun ω => (X₁ ω && X₂ ω, (X₂ ω, Ufn ω)))) =
      ∑ u : U, p2 u * binaryEntropy (if p2 u = 0 then 0 else p01 u / p2 u) := by
  intro w p11 p01 p2
  rw [condEntropy_bool_eq_expect_binaryEntropy P (fun ω => X₁ ω && X₂ ω) (fun ω => (X₂ ω, Ufn ω))]
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  -- When `X₂ = false`, `X₁ && X₂ = false` deterministically, so `p(false, u) = 0` and `h(0) = 0`!
  have hfalse : ∑ u : U,
      (P.map (fun ω => (X₂ ω, Ufn ω))).pmf (false, u) *
        binaryEntropy (if (P.map (fun ω => (X₂ ω, Ufn ω))).pmf (false, u) = 0 then 0
          else (P.map (fun ω => (X₁ ω && X₂ ω, (X₂ ω, Ufn ω)))).pmf (true, (false, u)) /
            (P.map (fun ω => (X₂ ω, Ufn ω))).pmf (false, u)) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have h0 : (P.map (fun ω => (X₁ ω && X₂ ω, (X₂ ω, Ufn ω)))).pmf (true, (false, u)) = 0 := by
      simp only [ProbDist.map]
      refine Finset.sum_eq_zero fun ω _ => ?_
      simp only [Prod.mk.injEq, ite_eq_right_iff]
      rintro ⟨h1, h2, _⟩; rw [h2, Bool.and_false] at h1; exact (Bool.false_ne_true h1).elim
    rw [h0, zero_div, ite_self, binaryEntropy_zero, mul_zero]
  rw [hfalse, add_zero]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hp2_eq : (P.map (fun ω => (X₂ ω, Ufn ω))).pmf (true, u) = p2 u := by
    dsimp only [p2, p11, p01]
    simp only [ProbDist.map, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rcases Bool.eq_false_or_eq_true (X₁ ω) with h1 | h1 <;>
      by_cases h2 : (X₂ ω, Ufn ω) = (true, u) <;> simp [h1, h2]
  have hp11_eq : (P.map (fun ω => (X₁ ω && X₂ ω, (X₂ ω, Ufn ω)))).pmf (true, (true, u)) = p11 u := by
    dsimp only [p11]
    simp only [ProbDist.map]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rcases Bool.eq_false_or_eq_true (X₁ ω) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (X₂ ω) with h2 | h2 <;>
      by_cases h3 : Ufn ω = u <;> simp [h1, h2, h3]
  simp only [hp2_eq, hp11_eq]
  by_cases h0 : p2 u = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have h1 : p11 u / p2 u = 1 - p01 u / p2 u := by
      field_simp [h0]; dsimp only [p2]; ring
    rw [h1, ← binaryEntropy_symm]

/-! ### Section 2: Deterministic BMC Transcript and Product-Event Independence -/

/-- Deterministic BMC transcript `(X₁^n, X₂^n, Y^n)` generated by causal encoders `(enc₁, enc₂)`
on message pair `(m₁, m₂)`. -/
def bmcRunY {n M₁ M₂ : ℕ}
    (enc₁ : ∀ i : Fin n, Fin M₁ → (Fin i.1 → Bool) → Bool)
    (enc₂ : ∀ i : Fin n, Fin M₂ → (Fin i.1 → Bool) → Bool)
    (m₁ : Fin M₁) (m₂ : Fin M₂) : ∀ k : ℕ, k < n → Bool
  | k, hk =>
    let hist : Fin k → Bool := fun j => bmcRunY enc₁ enc₂ m₁ m₂ j.1 (Nat.lt_trans j.2 hk)
    enc₁ ⟨k, hk⟩ m₁ hist && enc₂ ⟨k, hk⟩ m₂ hist

def bmcY {n M₁ M₂ : ℕ}
    (enc₁ : ∀ i : Fin n, Fin M₁ → (Fin i.1 → Bool) → Bool)
    (enc₂ : ∀ i : Fin n, Fin M₂ → (Fin i.1 → Bool) → Bool)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (i : Fin n) : Bool :=
  bmcRunY enc₁ enc₂ m₁ m₂ i.1 i.2

def bmcX1 {n M₁ M₂ : ℕ}
    (enc₁ : ∀ i : Fin n, Fin M₁ → (Fin i.1 → Bool) → Bool)
    (enc₂ : ∀ i : Fin n, Fin M₂ → (Fin i.1 → Bool) → Bool)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (i : Fin n) : Bool :=
  enc₁ i m₁ (fun j => bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩)

def bmcX2 {n M₁ M₂ : ℕ}
    (enc₁ : ∀ i : Fin n, Fin M₁ → (Fin i.1 → Bool) → Bool)
    (enc₂ : ∀ i : Fin n, Fin M₂ → (Fin i.1 → Bool) → Bool)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (i : Fin n) : Bool :=
  enc₂ i m₂ (fun j => bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩)

lemma bmcY_eq_and {n M₁ M₂ : ℕ}
    (enc₁ : ∀ i : Fin n, Fin M₁ → (Fin i.1 → Bool) → Bool)
    (enc₂ : ∀ i : Fin n, Fin M₂ → (Fin i.1 → Bool) → Bool)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (i : Fin n) :
    bmcY enc₁ enc₂ m₁ m₂ i = (bmcX1 enc₁ enc₂ m₁ m₂ i && bmcX2 enc₁ enc₂ m₁ m₂ i) := by
  unfold bmcY bmcX1 bmcX2
  conv_lhs => unfold bmcRunY
  rfl

/-- For the deterministic BMC, the channel transition weight `transSeq m₁ m₂ y` is `1` iff
`y i = (bmcY m₁ m₂ i, bmcY m₁ m₂ i)` for all `i`, and `0` otherwise. -/
lemma bmc_transSeq_eq_ite {n M₁ M₂ : ℕ}
    (enc₁ : ∀ i : Fin n, Fin M₁ → (Fin i.1 → Bool) → Bool)
    (enc₂ : ∀ i : Fin n, Fin M₂ → (Fin i.1 → Bool) → Bool)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (y : Fin n → Bool × Bool) :
    (∏ i : Fin n,
      binaryMultiplyingChannel.trans
        (enc₁ i m₁ (fun j => (y ⟨j.1, Nat.lt_trans j.2 i.2⟩).1),
         enc₂ i m₂ (fun j => (y ⟨j.1, Nat.lt_trans j.2 i.2⟩).2)) (y i)) =
    if y = fun i => (bmcY enc₁ enc₂ m₁ m₂ i, bmcY enc₁ enc₂ m₁ m₂ i) then 1 else 0 := by
  split_ifs with hy
  · subst hy
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [binaryMultiplyingChannel]
    rw [if_pos]
    exact Prod.ext (bmcY_eq_and enc₁ enc₂ m₁ m₂ i) (bmcY_eq_and enc₁ enc₂ m₁ m₂ i)
  · -- Find the smallest `k` where `y k ≠ (bmcY k, bmcY k)`!
    have hex : ∃ k : ℕ, ∃ hk : k < n, y ⟨k, hk⟩ ≠ (bmcY enc₁ enc₂ m₁ m₂ ⟨k, hk⟩, bmcY enc₁ enc₂ m₁ m₂ ⟨k, hk⟩) := by
      by_contra hall; push Not at hall
      exact hy (funext fun i => hall i.1 i.2)
    let k := Nat.find hex
    obtain ⟨hk, hne⟩ := Nat.find_spec hex
    have hprev : ∀ j : Fin k, y ⟨j.1, Nat.lt_trans j.2 hk⟩ =
        (bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 hk⟩, bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 hk⟩) := by
      intro j
      by_contra h
      exact Nat.find_min hex j.2 ⟨Nat.lt_trans j.2 hk, h⟩
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk⟩ : Fin n)) ?_
    simp only [binaryMultiplyingChannel]
    have hhist1 : (fun j : Fin k => (y ⟨j.1, Nat.lt_trans j.2 hk⟩).1) =
        fun j : Fin k => bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 hk⟩ :=
      funext fun j => congrArg Prod.fst (hprev j)
    have hhist2 : (fun j : Fin k => (y ⟨j.1, Nat.lt_trans j.2 hk⟩).2) =
        fun j : Fin k => bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 hk⟩ :=
      funext fun j => congrArg Prod.snd (hprev j)
    rw [hhist1, hhist2]
    have heq : (enc₁ ⟨k, hk⟩ m₁ (fun j => bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 hk⟩) &&
        enc₂ ⟨k, hk⟩ m₂ (fun j => bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 hk⟩)) =
        bmcY enc₁ enc₂ m₁ m₂ ⟨k, hk⟩ := (bmcY_eq_and enc₁ enc₂ m₁ m₂ ⟨k, hk⟩).symm
    rw [heq, if_neg hne]

/-- **Product-event characterization of the input-output history `U_i = (X₂^{i-1}, Y^{i-1})`**:
For any `i : Fin n` and history `(x₂h, yh) : (Fin i.1 → Bool) × (Fin i.1 → Bool)`,
`(m₁, m₂)` produces history `(x₂h, yh)` iff `P₁(m₁) ∧ P₂(m₂)` for predicates depending ONLY on
`m₁` and ONLY on `m₂` respectively! -/
lemma history_is_rectangle {n M₁ M₂ : ℕ}
    (enc₁ : ∀ i : Fin n, Fin M₁ → (Fin i.1 → Bool) → Bool)
    (enc₂ : ∀ i : Fin n, Fin M₂ → (Fin i.1 → Bool) → Bool)
    (i : Fin n) (x₂h yh : Fin i.1 → Bool) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    ((fun j : Fin i.1 => bmcX2 enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x₂h ∧
     (fun j : Fin i.1 => bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩) = yh) ↔
    ((∀ s : Fin i.1,
        (enc₁ ⟨s.1, Nat.lt_trans s.2 i.2⟩ m₁ (fun r : Fin s.1 => yh ⟨r.1, Nat.lt_trans r.2 s.2⟩) &&
          x₂h s) = yh s) ∧
     (∀ s : Fin i.1,
        enc₂ ⟨s.1, Nat.lt_trans s.2 i.2⟩ m₂ (fun r : Fin s.1 => yh ⟨r.1, Nat.lt_trans r.2 s.2⟩) = x₂h s)) := by
  constructor
  · rintro ⟨hx2, hy⟩
    have hy_pt : ∀ s : Fin i.1, bmcY enc₁ enc₂ m₁ m₂ ⟨s.1, Nat.lt_trans s.2 i.2⟩ = yh s :=
      fun s => congrFun hy s
    have hx2_pt : ∀ s : Fin i.1, bmcX2 enc₁ enc₂ m₁ m₂ ⟨s.1, Nat.lt_trans s.2 i.2⟩ = x₂h s :=
      fun s => congrFun hx2 s
    constructor
    · intro s
      have h1 := bmcY_eq_and enc₁ enc₂ m₁ m₂ ⟨s.1, Nat.lt_trans s.2 i.2⟩
      rw [hy_pt s, hx2_pt s] at h1
      unfold bmcX1 at h1
      have hhist : (fun r : Fin s.1 => bmcY enc₁ enc₂ m₁ m₂ ⟨r.1, Nat.lt_trans r.2 (Nat.lt_trans s.2 i.2)⟩) =
          fun r : Fin s.1 => yh ⟨r.1, Nat.lt_trans r.2 s.2⟩ :=
        funext fun r => hy_pt ⟨r.1, Nat.lt_trans r.2 s.2⟩
      rw [hhist] at h1
      exact h1.symm
    · intro s
      have h2 := hx2_pt s
      unfold bmcX2 at h2
      have hhist : (fun r : Fin s.1 => bmcY enc₁ enc₂ m₁ m₂ ⟨r.1, Nat.lt_trans r.2 (Nat.lt_trans s.2 i.2)⟩) =
          fun r : Fin s.1 => yh ⟨r.1, Nat.lt_trans r.2 s.2⟩ :=
        funext fun r => hy_pt ⟨r.1, Nat.lt_trans r.2 s.2⟩
      rwa [hhist] at h2
  · rintro ⟨h1, h2⟩
    -- Strong induction on `k < i.1` proving `bmcX2 ... = x₂h` and `bmcY ... = yh` simultaneously!
    have hind : ∀ k : ℕ, (hk : k < i.1) →
        bmcX2 enc₁ enc₂ m₁ m₂ ⟨k, Nat.lt_trans hk i.2⟩ = x₂h ⟨k, hk⟩ ∧
        bmcY enc₁ enc₂ m₁ m₂ ⟨k, Nat.lt_trans hk i.2⟩ = yh ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have hhist : (fun r : Fin k => bmcY enc₁ enc₂ m₁ m₂ ⟨r.1, Nat.lt_trans r.2 (Nat.lt_trans hk i.2)⟩) =
            fun r : Fin k => yh ⟨r.1, Nat.lt_trans r.2 hk⟩ :=
          funext fun r => (ih r.1 r.2 (Nat.lt_trans r.2 hk)).2
        have hx2k : bmcX2 enc₁ enc₂ m₁ m₂ ⟨k, Nat.lt_trans hk i.2⟩ = x₂h ⟨k, hk⟩ := by
          unfold bmcX2; rw [hhist]; exact h2 ⟨k, hk⟩
        have hyk : bmcY enc₁ enc₂ m₁ m₂ ⟨k, Nat.lt_trans hk i.2⟩ = yh ⟨k, hk⟩ := by
          rw [bmcY_eq_and, hx2k]; unfold bmcX1; rw [hhist]; exact h1 ⟨k, hk⟩
        exact ⟨hx2k, hyk⟩
    exact ⟨funext fun s => (hind s.1 s.2).1, funext fun s => (hind s.1 s.2).2⟩

/-- **Conditional independence `X_{1,i} ⊥ X_{2,i} | U_i`**: under uniform `(m₁, m₂) : Fin M₁ × Fin M₂`,
for every history `u = (x₂h, yh)`, the joint counts factor! -/
lemma bmc_cond_indep_at_step {n M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : ∀ i : Fin n, Fin M₁ → (Fin i.1 → Bool) → Bool)
    (enc₂ : ∀ i : Fin n, Fin M₂ → (Fin i.1 → Bool) → Bool)
    (i : Fin n) (u : (Fin i.1 → Bool) × (Fin i.1 → Bool)) :
    letI : Nonempty (Fin M₁ × Fin M₂) := ⟨(⟨0, hM₁⟩, ⟨0, hM₂⟩)⟩
    let P : ProbDist (Fin M₁ × Fin M₂) := ProbDist.uniform
    let Ufn : Fin M₁ × Fin M₂ → (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun m =>
      (fun j => bmcX2 enc₁ enc₂ m.1 m.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩,
       fun j => bmcY enc₁ enc₂ m.1 m.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
    let X₁ : Fin M₁ × Fin M₂ → Bool := fun m => bmcX1 enc₁ enc₂ m.1 m.2 i
    let X₂ : Fin M₁ × Fin M₂ → Bool := fun m => bmcX2 enc₁ enc₂ m.1 m.2 i
    ∀ a b : Bool,
      (P.map (fun m => (X₁ m, X₂ m, Ufn m))).pmf (a, b, u) * (P.map Ufn).pmf u =
      (P.map (fun m => (X₁ m, Ufn m))).pmf (a, u) * (P.map (fun m => (X₂ m, Ufn m))).pmf (b, u) := by
  intro P Ufn X₁ X₂ a b
  let P₁ : Fin M₁ → Prop := fun m₁ =>
    ∀ s : Fin i.1,
      (enc₁ ⟨s.1, Nat.lt_trans s.2 i.2⟩ m₁ (fun r : Fin s.1 => u.2 ⟨r.1, Nat.lt_trans r.2 s.2⟩) &&
        u.1 s) = u.2 s
  let P₂ : Fin M₂ → Prop := fun m₂ =>
    ∀ s : Fin i.1,
      enc₂ ⟨s.1, Nat.lt_trans s.2 i.2⟩ m₂ (fun r : Fin s.1 => u.2 ⟨r.1, Nat.lt_trans r.2 s.2⟩) = u.1 s
  have hrect : ∀ m₁ m₂, Ufn (m₁, m₂) = u ↔ P₁ m₁ ∧ P₂ m₂ := fun m₁ m₂ => by
    dsimp only [Ufn]; rw [Prod.mk.injEq]; exact history_is_rectangle enc₁ enc₂ i u.1 u.2 m₁ m₂
  let c : ℝ := 1 / ((M₁ * M₂ : ℕ) : ℝ)
  have hpmf_P : ∀ m : Fin M₁ × Fin M₂, P.pmf m = c := fun m => by
    simp [P, ProbDist.uniform, c, Fintype.card_prod]
  let A₁ : ℝ := ∑ m₁ : Fin M₁, if P₁ m₁ then (1 : ℝ) else 0
  let A₂ : ℝ := ∑ m₂ : Fin M₂, if P₂ m₂ then (1 : ℝ) else 0
  let B₁ : ℝ := ∑ m₁ : Fin M₁, if P₁ m₁ ∧ enc₁ i m₁ u.2 = a then (1 : ℝ) else 0
  let B₂ : ℝ := ∑ m₂ : Fin M₂, if P₂ m₂ ∧ enc₂ i m₂ u.2 = b then (1 : ℝ) else 0
  have hU : (P.map Ufn).pmf u = c * (A₁ * A₂) := by
    simp only [ProbDist.map, hpmf_P, Fintype.sum_prod_type]
    have : ∀ m₁ m₂, (if Ufn (m₁, m₂) = u then c else 0) =
        c * ((if P₁ m₁ then (1 : ℝ) else 0) * (if P₂ m₂ then (1 : ℝ) else 0)) := fun m₁ m₂ => by
      simp only [hrect m₁ m₂]; by_cases h1 : P₁ m₁ <;> by_cases h2 : P₂ m₂ <;> simp [h1, h2]
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, A₁, A₂]
  have hX1U : (P.map (fun m => (X₁ m, Ufn m))).pmf (a, u) = c * (B₁ * A₂) := by
    simp only [ProbDist.map, hpmf_P, Fintype.sum_prod_type]
    have : ∀ m₁ m₂, (if (X₁ (m₁, m₂), Ufn (m₁, m₂)) = (a, u) then c else 0) =
        c * ((if P₁ m₁ ∧ enc₁ i m₁ u.2 = a then (1 : ℝ) else 0) * (if P₂ m₂ then (1 : ℝ) else 0)) := by
      intro m₁ m₂
      simp only [Prod.mk.injEq, hrect m₁ m₂]
      by_cases h1 : P₁ m₁ <;> by_cases h2 : P₂ m₂
      · have hyu : (fun j : Fin i.1 => bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩) = u.2 :=
          ((hrect m₁ m₂).mpr ⟨h1, h2⟩ |> congrArg Prod.snd)
        have hX1 : X₁ (m₁, m₂) = enc₁ i m₁ u.2 := by unfold X₁ bmcX1; rw [hyu]
        rw [hX1]; by_cases ha : enc₁ i m₁ u.2 = a <;> simp [h1, h2, ha]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, B₁, A₂]
  have hX2U : (P.map (fun m => (X₂ m, Ufn m))).pmf (b, u) = c * (A₁ * B₂) := by
    simp only [ProbDist.map, hpmf_P, Fintype.sum_prod_type]
    have : ∀ m₁ m₂, (if (X₂ (m₁, m₂), Ufn (m₁, m₂)) = (b, u) then c else 0) =
        c * ((if P₁ m₁ then (1 : ℝ) else 0) * (if P₂ m₂ ∧ enc₂ i m₂ u.2 = b then (1 : ℝ) else 0)) := by
      intro m₁ m₂
      simp only [Prod.mk.injEq, hrect m₁ m₂]
      by_cases h1 : P₁ m₁ <;> by_cases h2 : P₂ m₂
      · have hyu : (fun j : Fin i.1 => bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩) = u.2 :=
          ((hrect m₁ m₂).mpr ⟨h1, h2⟩ |> congrArg Prod.snd)
        have hX2 : X₂ (m₁, m₂) = enc₂ i m₂ u.2 := by unfold X₂ bmcX2; rw [hyu]
        rw [hX2]; by_cases hb : enc₂ i m₂ u.2 = b <;> simp [h1, h2, hb]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, A₁, B₂]
  have hX12U : (P.map (fun m => (X₁ m, X₂ m, Ufn m))).pmf (a, b, u) = c * (B₁ * B₂) := by
    simp only [ProbDist.map, hpmf_P, Fintype.sum_prod_type]
    have : ∀ m₁ m₂, (if (X₁ (m₁, m₂), X₂ (m₁, m₂), Ufn (m₁, m₂)) = (a, b, u) then c else 0) =
        c * ((if P₁ m₁ ∧ enc₁ i m₁ u.2 = a then (1 : ℝ) else 0) *
             (if P₂ m₂ ∧ enc₂ i m₂ u.2 = b then (1 : ℝ) else 0)) := by
      intro m₁ m₂
      simp only [Prod.mk.injEq, hrect m₁ m₂]
      by_cases h1 : P₁ m₁ <;> by_cases h2 : P₂ m₂
      · have hyu : (fun j : Fin i.1 => bmcY enc₁ enc₂ m₁ m₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩) = u.2 :=
          ((hrect m₁ m₂).mpr ⟨h1, h2⟩ |> congrArg Prod.snd)
        have hX1 : X₁ (m₁, m₂) = enc₁ i m₁ u.2 := by unfold X₁ bmcX1; rw [hyu]
        have hX2 : X₂ (m₁, m₂) = enc₂ i m₂ u.2 := by unfold X₂ bmcX2; rw [hyu]
        rw [hX1, hX2]; by_cases ha : enc₁ i m₁ u.2 = a <;> by_cases hb : enc₂ i m₂ u.2 = b <;>
          simp [h1, h2, ha, hb]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, B₁, B₂]
  rw [hU, hX1U, hX2U, hX12U]; ring

/-! ### Section 3: Lemma 1 — Input-History Genie Converse -/

set_option maxHeartbeats 800000 in
/-- **Lemma 1 (`lem:genie_converse`)**: Every operationally achievable rate pair on Blackwell's
binary multiplying channel lies in `closure R_genie`, hence
`twcCapacityRegion binaryMultiplyingChannel ⊆ closure R_genie`. -/
theorem input_history_genie_converse :
    twcCapacityRegion binaryMultiplyingChannel ⊆ closure R_genie := by
  unfold twcCapacityRegion
  refine closure_minimal ?_ isClosed_closure
  rintro ⟨R₁, R₂⟩ ⟨hR₁, hR₂, hach⟩
  dsimp only at hR₁ hR₂ hach
  rw [Metric.mem_closure_iff]
  intro δ hδ
  -- Choose `ε > 0` and large `n ≥ 1` so that Fano's slack is `< δ / 2`:
  let ε : ℝ := min (1 / 4) (δ / (4 * (R₁ + R₂ + 2)))
  have hε : 0 < ε := by
    dsimp only [ε]; exact lt_min (by norm_num) (div_pos hδ (by linarith))
  obtain ⟨N, hN⟩ := hach ε hε
  obtain ⟨n, hnN, hn_big⟩ : ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ (4 : ℝ) / (n : ℝ) < δ / 2 := by
    refine ⟨max (max N 1) (Nat.ceil (8 / δ) + 1), le_trans (le_max_left _ _) (le_max_left _ _), ?_, ?_⟩
    · exact lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) (le_max_left _ _))
    · have h1 : (8 / δ : ℝ) < (max (max N 1) (Nat.ceil (8 / δ) + 1) : ℕ) := by
        have h2 : (Nat.ceil (8 / δ) : ℝ) < (Nat.ceil (8 / δ) + 1 : ℕ) := by push_cast; linarith
        exact lt_of_le_of_lt (Nat.le_ceil _) (lt_of_lt_of_le h2 (by exact_mod_cast le_max_right _ _))
      have hpos : (0 : ℝ) < (max (max N 1) (Nat.ceil (8 / δ) + 1) : ℕ) :=
        lt_trans (by positivity) h1
      rw [div_lt_iff₀ hpos, ← div_lt_iff₀' (by positivity : (0 : ℝ) < δ / 2)]
      linarith [show (4 : ℝ) / (δ / 2) = 8 / δ by field_simp [hδ.ne']; ring]
  obtain ⟨hn_pos, hn_small⟩ := hn_big
  let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  have hM₁ : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  obtain ⟨enc₁, enc₂, dec₁, dec₂, herr⟩ := hN n hnN
  letI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  letI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  let P : ProbDist (Fin M₁ × Fin M₂) := ProbDist.uniform
  -- Deterministic code outputs
  let Yfn : Fin M₁ × Fin M₂ → Fin n → Bool := fun m => bmcY enc₁ enc₂ m.1 m.2
  let X1fn : Fin M₁ × Fin M₂ → Fin n → Bool := fun m => bmcX1 enc₁ enc₂ m.1 m.2
  let X2fn : Fin M₁ × Fin M₂ → Fin n → Bool := fun m => bmcX2 enc₁ enc₂ m.1 m.2
  -- Step 1: Relate `estErrorProb` of `dec₂` and `dec₁` to `err ≤ ε`!
  have herr_simp : ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        (if dec₁ m₁ (Yfn (m₁, m₂)) ≠ m₂ ∨ dec₂ m₂ (Yfn (m₁, m₂)) ≠ m₁ then (1 : ℝ) else 0) ≤ ε := by
    refine le_trans ?_ herr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => ?_
    let y₀ : Fin n → Bool × Bool := fun i => (Yfn (m₁, m₂) i, Yfn (m₁, m₂) i)
    have hsum : (∑ y : Fin n → Bool × Bool,
        if dec₁ m₁ (fun i => (y i).1) ≠ m₂ ∨ dec₂ m₂ (fun i => (y i).2) ≠ m₁ then
          ∏ i : Fin n, binaryMultiplyingChannel.trans
            (enc₁ i m₁ (fun j => (y ⟨j.1, Nat.lt_trans j.2 i.2⟩).1),
             enc₂ i m₂ (fun j => (y ⟨j.1, Nat.lt_trans j.2 i.2⟩).2)) (y i)
        else 0) =
        if dec₁ m₁ (Yfn (m₁, m₂)) ≠ m₂ ∨ dec₂ m₂ (Yfn (m₁, m₂)) ≠ m₁ then 1 else 0 := by
      simp_rw [bmc_transSeq_eq_ite enc₁ enc₂ m₁ m₂]
      rw [Finset.sum_eq_single y₀]
      · simp [y₀, Yfn]
      · intro y _ hy; simp [y₀, Yfn, hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hsum.ge
  -- Error probabilities for Fano's inequality:
  let P₁ : ProbDist (Fin M₁ × ((Fin n → Bool) × Fin M₂)) := P.map (fun m => (m.1, (Yfn m, m.2)))
  let g₁ : (Fin n → Bool) × Fin M₂ → Fin M₁ := fun yw => dec₂ yw.2 yw.1
  have hpe1_le : estErrorProb P₁ g₁ ≤ ε := by
    refine le_trans ?_ herr_simp
    unfold estErrorProb
    have hrew : (∑ x : Fin M₁ × ((Fin n → Bool) × Fin M₂), if g₁ x.2 ≠ x.1 then P₁.pmf x else 0) =
        ∑ m : Fin M₁ × Fin M₂, if dec₂ m.2 (Yfn m) ≠ m.1 then P.pmf m else 0 := by
      have h1 : (∑ x : Fin M₁ × ((Fin n → Bool) × Fin M₂), if g₁ x.2 ≠ x.1 then P₁.pmf x else 0) =
          ∑ x : Fin M₁ × ((Fin n → Bool) × Fin M₂),
            ∑ m : Fin M₁ × Fin M₂, if g₁ x.2 ≠ x.1 ∧ (m.1, (Yfn m, m.2)) = x then P.pmf m else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : g₁ x.2 ≠ x.1
        · rw [if_pos h]
          simp only [P₁, ProbDist.map]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : (m.1, (Yfn m, m.2)) = x
          · simp only [hm, ↓reduceIte, and_true]; exact (if_pos h).symm
          · simp only [hm, and_false, ↓reduceIte]
        · rw [if_neg h]
          exact (Finset.sum_eq_zero fun m _ => if_neg (fun h' => h h'.1)).symm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (m.1, (Yfn m, m.2))]
      · by_cases h1' : dec₂ m.2 (Yfn m) ≠ m.1
        · rw [if_pos ⟨h1', rfl⟩, if_pos h1']
        · rw [if_neg (fun h' => h1' h'.1), if_neg h1']
      · intro x _ hx; exact if_neg (fun h' => hx h'.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ m : Fin M₁ × Fin M₂, if dec₂ m.2 (Yfn m) ≠ m.1 then P.pmf m else 0)
    · exact le_of_eq ((Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl).trans hrew)
    rw [Fintype.sum_prod_type]
    have hpmf : ∀ m₁ m₂, P.pmf (m₁, m₂) = (1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) := fun _ _ => by
      simp [P, ProbDist.uniform, Fintype.card_prod]
    simp_rw [hpmf]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m₂ _ => ?_
    by_cases h1 : dec₂ m₂ (Yfn (m₁, m₂)) ≠ m₁ <;> by_cases h2 : dec₁ m₁ (Yfn (m₁, m₂)) ≠ m₂ <;>
      simp [h1, h2]
    positivity
  let P₂ : ProbDist (Fin M₂ × ((Fin n → Bool) × Fin M₁)) := P.map (fun m => (m.2, (Yfn m, m.1)))
  let g₂ : (Fin n → Bool) × Fin M₁ → Fin M₂ := fun yw => dec₁ yw.2 yw.1
  have hpe2_le : estErrorProb P₂ g₂ ≤ ε := by
    refine le_trans ?_ herr_simp
    unfold estErrorProb
    have hrew : (∑ x : Fin M₂ × ((Fin n → Bool) × Fin M₁), if g₂ x.2 ≠ x.1 then P₂.pmf x else 0) =
        ∑ m : Fin M₁ × Fin M₂, if dec₁ m.1 (Yfn m) ≠ m.2 then P.pmf m else 0 := by
      have h1 : (∑ x : Fin M₂ × ((Fin n → Bool) × Fin M₁), if g₂ x.2 ≠ x.1 then P₂.pmf x else 0) =
          ∑ x : Fin M₂ × ((Fin n → Bool) × Fin M₁),
            ∑ m : Fin M₁ × Fin M₂, if g₂ x.2 ≠ x.1 ∧ (m.2, (Yfn m, m.1)) = x then P.pmf m else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : g₂ x.2 ≠ x.1
        · rw [if_pos h]
          simp only [P₂, ProbDist.map]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : (m.2, (Yfn m, m.1)) = x
          · simp only [hm, ↓reduceIte, and_true]; exact (if_pos h).symm
          · simp only [hm, and_false, ↓reduceIte]
        · rw [if_neg h]
          exact (Finset.sum_eq_zero fun m _ => if_neg (fun h' => h h'.1)).symm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (m.2, (Yfn m, m.1))]
      · by_cases h1' : dec₁ m.1 (Yfn m) ≠ m.2
        · rw [if_pos ⟨h1', rfl⟩, if_pos h1']
        · rw [if_neg (fun h' => h1' h'.1), if_neg h1']
      · intro x _ hx; exact if_neg (fun h' => hx h'.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ m : Fin M₁ × Fin M₂, if dec₁ m.1 (Yfn m) ≠ m.2 then P.pmf m else 0)
    · exact le_of_eq ((Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl).trans hrew)
    rw [Fintype.sum_prod_type]
    have hpmf : ∀ m₁ m₂, P.pmf (m₁, m₂) = (1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) := fun _ _ => by
      simp [P, ProbDist.uniform, Fintype.card_prod]
    simp_rw [hpmf]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m₂ _ => ?_
    by_cases h1 : dec₁ m₁ (Yfn (m₁, m₂)) ≠ m₂ <;> by_cases h2 : dec₂ m₂ (Yfn (m₁, m₂)) ≠ m₁ <;>
      simp [h1, h2]
    positivity
  -- Step 2: Apply Fano's inequality to obtain lower bounds on `H(Y^n | W₂)` and `H(Y^n | W₁)`!
  have hFano1 := fano_inequality_card P₁ g₁
  have hFano2 := fano_inequality_card P₂ g₂
  have hbe_le_one : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → binaryEntropy x ≤ 1 := fun x hx0 hx1 => by
    have h := one_sub_binaryEntropy_ge_quad hx0 hx1
    linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_pos one_lt_two).le)
      (sq_nonneg (x - 1 / 2))]
  have hH_M1 : shannonEntropy (P.map Prod.fst) = log2 (M₁ : ℝ) := by
    have hunif : P.map Prod.fst = ProbDist.uniform := by
      apply probDist_ext; intro m₁
      simp only [ProbDist.map, P, ProbDist.uniform, Fintype.sum_prod_type, Fintype.card_prod,
        Fintype.card_fin]
      rw [Finset.sum_eq_single m₁]
      · simp [Finset.sum_const, nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr hM₁.ne', Nat.cast_ne_zero.mpr hM₂.ne']
      · intro m₁' _ hm₁'; exact Finset.sum_eq_zero fun _ _ => by simp [hm₁']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hunif]
    unfold shannonEntropy ProbDist.uniform negPLogP log2
    have hpos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
    simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      not_le.mpr (one_div_pos.mpr hpos), ↓reduceIte, Real.log_div one_ne_zero hpos.ne',
      Real.log_one, zero_sub]
    field_simp [hpos.ne']
  have hH_M2 : shannonEntropy (P.map Prod.snd) = log2 (M₂ : ℝ) := by
    have hunif : P.map Prod.snd = ProbDist.uniform := by
      apply probDist_ext; intro m₂
      simp only [ProbDist.map, P, ProbDist.uniform, Fintype.sum_prod_type, Fintype.card_prod,
        Fintype.card_fin]
      rw [Finset.sum_comm, Finset.sum_eq_single m₂]
      · simp [Finset.sum_const, nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr hM₁.ne', Nat.cast_ne_zero.mpr hM₂.ne']
      · intro m₂' _ hm₂'; exact Finset.sum_eq_zero fun _ _ => by simp [hm₂']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hunif]
    unfold shannonEntropy ProbDist.uniform negPLogP log2
    have hpos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr hM₂
    simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      not_le.mpr (one_div_pos.mpr hpos), ↓reduceIte, Real.log_div one_ne_zero hpos.ne',
      Real.log_one, zero_sub]
    field_simp [hpos.ne']
  have hH_P : shannonEntropy P = log2 (M₁ : ℝ) + log2 (M₂ : ℝ) := by
    unfold shannonEntropy P ProbDist.uniform negPLogP log2
    have hpos1 : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
    have hpos2 : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr hM₂
    have hpos : (0 : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := mul_pos hpos1 hpos2
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, not_le.mpr (one_div_pos.mpr hpos), ↓reduceIte,
      Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub, Real.log_mul hpos1.ne' hpos2.ne']
    field_simp [hpos1.ne', hpos2.ne']
  -- Identity: `H(W₁ | Y^n, W₂) = H(W₁) - H(Y^n | W₂)` because `Y^n` is deterministic in `(W₁, W₂)`!
  have hH_Y_given_W2 : log2 (M₁ : ℝ) - condEntropy P₁ = condEntropy (P.map (fun m => (Yfn m, m.2))) := by
    dsimp only [condEntropy, jointEntropy, P₁]
    have hP1_ent : shannonEntropy (P.map (fun m => (m.1, (Yfn m, m.2)))) = shannonEntropy P := by
      let e : (Fin M₁ × Fin M₂) × (Fin n → Bool) ≃ Fin M₁ × (Fin n → Bool) × Fin M₂ :=
        { toFun := fun t => (t.1.1, (t.2, t.1.2))
          invFun := fun t => ((t.1, t.2.2), t.2.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have : P.map (fun m => (m.1, (Yfn m, m.2))) = (P.map (fun m => (m, Yfn m))).map e := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropy_map_equiv e, shannonEntropy_map_det]
    have hP1_snd : (P.map (fun m => (m.1, (Yfn m, m.2)))).snd = P.map (fun m => (Yfn m, m.2)) := by
      apply probDist_ext; intro yw
      simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m.1]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hYW2_snd : (P.map (fun m => (Yfn m, m.2))).snd = P.map Prod.snd := by
      apply probDist_ext; intro m₂
      simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (Yfn m)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hP1_ent, hP1_snd, hYW2_snd, hH_P, hH_M2]; ring
  have hH_Y_given_W1 : log2 (M₂ : ℝ) - condEntropy P₂ = condEntropy (P.map (fun m => (Yfn m, m.1))) := by
    dsimp only [condEntropy, jointEntropy, P₂]
    have hP2_ent : shannonEntropy (P.map (fun m => (m.2, (Yfn m, m.1)))) = shannonEntropy P := by
      let e : (Fin M₁ × Fin M₂) × (Fin n → Bool) ≃ Fin M₂ × (Fin n → Bool) × Fin M₁ :=
        { toFun := fun t => (t.1.2, (t.2, t.1.1))
          invFun := fun t => ((t.2.2, t.1), t.2.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have : P.map (fun m => (m.2, (Yfn m, m.1))) = (P.map (fun m => (m, Yfn m))).map e := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropy_map_equiv e, shannonEntropy_map_det]
    have hP2_snd : (P.map (fun m => (m.2, (Yfn m, m.1)))).snd = P.map (fun m => (Yfn m, m.1)) := by
      apply probDist_ext; intro yw
      simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m.2]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hYW1_snd : (P.map (fun m => (Yfn m, m.1))).snd = P.map Prod.fst := by
      apply probDist_ext; intro m₁
      simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (Yfn m)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hP2_ent, hP2_snd, hYW1_snd, hH_P, hH_M1]; ring
  -- Also `H(Y^n | W₁) ≤ H(X₂^n, Y^n | W₁)` (revealing `X₂^n` to Terminal 1!)
  have hH_Y_le_X2Y : condEntropy (P.map (fun m => (Yfn m, m.1))) ≤
      condEntropy (P.map (fun m => ((fun i => (X2fn m i, Yfn m i)), m.1))) := by
    dsimp only [condEntropy, jointEntropy]
    have h1 : shannonEntropy (P.map (fun m => (Yfn m, m.1))) ≤
        shannonEntropy (P.map (fun m => ((fun i => (X2fn m i, Yfn m i)), m.1))) := by
      have : P.map (fun m => (Yfn m, m.1)) =
          (P.map (fun m => ((fun i => (X2fn m i, Yfn m i)), m.1))).map
            (fun t => (fun i => (t.1 i).2, t.2)) := by
        rw [probDist_map_comp]; rfl
      rw [this]; exact shannonEntropy_map_le _ _
    have hsnd1 : (P.map (fun m => (Yfn m, m.1))).snd = P.map Prod.fst := by
      apply probDist_ext; intro m₁
      simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (Yfn m)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsnd2 : (P.map (fun m => ((fun i => (X2fn m i, Yfn m i)), m.1))).snd = P.map Prod.fst := by
      apply probDist_ext; intro m₁
      simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (fun i => (X2fn m i, Yfn m i))]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsnd1, hsnd2]; linarith
  -- Step 3: Upper-bound `H(Y^n | W₂)`, `H(X₂^n, Y^n | W₁)`, and the two `U`-free terms!
  -- Define the time-shared auxiliary alphabet `U_all := Σ i : Fin n, (Fin i.1 → Bool) × (Fin i.1 → Bool)`.
  let U_t := Σ i : Fin n, (Fin i.1 → Bool) × (Fin i.1 → Bool)
  let Ufn_i : ∀ i : Fin n, Fin M₁ × Fin M₂ → (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun i m =>
    (fun j => X2fn m ⟨j.1, Nat.lt_trans j.2 i.2⟩,
     fun j => Yfn m ⟨j.1, Nat.lt_trans j.2 i.2⟩)
  let wU : U_t → ℝ := fun u => (1 / (n : ℝ)) * (P.map (Ufn_i u.1)).pmf u.2
  let TU : U_t → ℝ := fun u =>
    if (P.map (Ufn_i u.1)).pmf u.2 = 0 then 0
    else (P.map (fun m => (X1fn m u.1, Ufn_i u.1 m))).pmf (false, u.2) / (P.map (Ufn_i u.1)).pmf u.2
  let BU : U_t → ℝ := fun u =>
    if (P.map (Ufn_i u.1)).pmf u.2 = 0 then 0
    else (P.map (fun m => (X2fn m u.1, Ufn_i u.1 m))).pmf (true, u.2) / (P.map (Ufn_i u.1)).pmf u.2
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hwU_nn : ∀ u : U_t, 0 ≤ wU u := fun u => mul_nonneg (by positivity) ((P.map _).nonneg _)
  have hwU_sum : ∑ u : U_t, wU u = 1 := by
    rw [Fintype.sum_sigma]
    simp only [wU, ← Finset.mul_sum, (P.map _).sum_one, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_r.ne']
  have hTU_bd : ∀ u : U_t, 0 ≤ TU u ∧ TU u ≤ 1 := fun u => by
    dsimp only [TU]; split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < (P.map (Ufn_i u.1)).pmf u.2 := lt_of_le_of_ne ((P.map _).nonneg _) (Ne.symm h0)
      refine ⟨div_nonneg ((P.map _).nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
      simp only [ProbDist.map]
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (Prod.mk.inj h1).2 h2
      · exact P.nonneg m
      · exact le_rfl
  have hBU_bd : ∀ u : U_t, 0 ≤ BU u ∧ BU u ≤ 1 := fun u => by
    dsimp only [BU]; split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < (P.map (Ufn_i u.1)).pmf u.2 := lt_of_le_of_ne ((P.map _).nonneg _) (Ne.symm h0)
      refine ⟨div_nonneg ((P.map _).nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
      simp only [ProbDist.map]
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (Prod.mk.inj h1).2 h2
      · exact P.nonneg m
      · exact le_rfl
  -- Bound 1: `H(Y^n | W₂) ≤ n * ∑ u, wU u * (BU u * h(TU u))`
  have hB1 : condEntropy (P.map (fun m => (Yfn m, m.2))) ≤
      (n : ℝ) * ∑ u : U_t, wU u * (BU u * binaryEntropy (TU u)) := by
    rw [condEntropy_seq_chain_rule P Prod.snd n Yfn, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    -- `H(Y_i | Y^{<i}, W₂) ≤ H(Y_i | X₂_i, U_i)` since `(X₂_i, U_i)` is a deterministic function of `(Y^{<i}, W₂)`!
    let φ₁ : (Fin i.1 → Bool) × Fin M₂ → Bool × (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun yw =>
      (enc₂ i yw.2 yw.1,
       (fun s : Fin i.1 => enc₂ ⟨s.1, Nat.lt_trans s.2 i.2⟩ yw.2 (fun r : Fin s.1 => yw.1 ⟨r.1, Nat.lt_trans r.2 s.2⟩),
        yw.1))
    have hfac := condEntropy_map_le_of_factor P (fun m => Yfn m i)
      (fun m => (fun j : Fin i.1 => Yfn m ⟨j.1, Nat.lt_trans j.2 i.2⟩, m.2)) φ₁
    have hφ1_eq : (fun m : Fin M₁ × Fin M₂ => (Yfn m i, φ₁ (fun j : Fin i.1 => Yfn m ⟨j.1, Nat.lt_trans j.2 i.2⟩, m.2))) =
        fun m => (X1fn m i && X2fn m i, (X2fn m i, Ufn_i i m)) := by
      funext m; apply Prod.ext
      · exact bmcY_eq_and enc₁ enc₂ m.1 m.2 i
      · apply Prod.ext
        · rfl
        · apply Prod.ext
          · funext s; rfl
          · rfl
    rw [hφ1_eq] at hfac
    refine le_trans hfac ?_
    rw [condEntropy_bmc_given_X2U P (fun m => X1fn m i) (fun m => X2fn m i) (Ufn_i i)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    dsimp only [wU, BU, TU]
    -- Apply conditional independence `bmc_cond_indep_at_step`!
    have hind01 := bmc_cond_indep_at_step hM₁ hM₂ enc₁ enc₂ i h false true
    have hind11 := bmc_cond_indep_at_step hM₁ hM₂ enc₁ enc₂ i h true true
    set wu := (P.map (Ufn_i i)).pmf h
    set p11 := (P.map (fun m => (X1fn m i, X2fn m i, Ufn_i i m))).pmf (true, true, h)
    set p01 := (P.map (fun m => (X1fn m i, X2fn m i, Ufn_i i m))).pmf (false, true, h)
    have hp2_eq : p11 + p01 = (P.map (fun m => (X2fn m i, Ufn_i i m))).pmf (true, h) := by
      dsimp only [p11, p01]; simp only [ProbDist.map, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rcases Bool.eq_false_or_eq_true (X1fn m i) with hX | hX <;> simp [hX]
    change (p11 + p01) * binaryEntropy (if p11 + p01 = 0 then 0 else p01 / (p11 + p01)) ≤
      (n : ℝ) * (1 / (n : ℝ) * wu *
        ((if wu = 0 then 0 else (P.map (fun m => (X2fn m i, Ufn_i i m))).pmf (true, h) / wu) *
          binaryEntropy (if wu = 0 then 0 else (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) / wu)))
    by_cases hwu0 : wu = 0
    · have hp2_0 : p11 + p01 = 0 := by
        rw [hp2_eq]; simp only [ProbDist.map]
        have hwu_sum0 := hwu0
        simp only [wu, ProbDist.map] at hwu_sum0
        exact Finset.sum_eq_zero fun m _ => by
          split_ifs with h1
          · have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ => by
              split_ifs <;> [exact P.nonneg m'; exact le_rfl])).mp hwu_sum0 m (Finset.mem_univ m)
            have h12 : Ufn_i i m = h := (Prod.mk.inj h1).2
            simpa [h12] using h2
          · rfl
      rw [hp2_0, hwu0]; simp
    · by_cases hp2_0 : p11 + p01 = 0
      · have hbu0 : (P.map (fun m => (X2fn m i, Ufn_i i m))).pmf (true, h) = 0 := hp2_eq ▸ hp2_0
        rw [hp2_0, hbu0, if_neg hwu0]; simp
      · have hratio : p01 / (p11 + p01) =
            (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) / wu := by
          rw [hp2_eq] at hp2_0 ⊢
          have h1 : p01 * wu = (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) *
              (P.map (fun m => (X2fn m i, Ufn_i i m))).pmf (true, h) := hind01
          field_simp [hp2_0, hwu0]
          linarith
        rw [if_neg hp2_0, if_neg hwu0, if_neg hwu0, hratio, hp2_eq]
        have heq : (n : ℝ) * (1 / (n : ℝ) * wu *
            ((P.map (fun m => (X2fn m i, Ufn_i i m))).pmf (true, h) / wu *
              binaryEntropy ((P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) / wu))) =
          (P.map (fun m => (X2fn m i, Ufn_i i m))).pmf (true, h) *
            binaryEntropy ((P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) / wu) := by
          field_simp [hn_r.ne', hwu0]
        rw [heq]
  -- Bound 2: `H(X₂^n, Y^n | W₁) ≤ n * ∑ u, wU u * h(BU u)`
  have hB2 : condEntropy (P.map (fun m => ((fun i => (X2fn m i, Yfn m i)), m.1))) ≤
      (n : ℝ) * ∑ u : U_t, wU u * binaryEntropy (BU u) := by
    rw [condEntropy_seq_chain_rule P Prod.fst n (fun m i => (X2fn m i, Yfn m i)),
      Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    -- `Y_i = X₁_i && X₂_i` is deterministic in `(X₂_i, (X₂^{<i}, Y^{<i}), W₁)`!
    let φ_y : Bool → ((Fin i.1 → Bool × Bool) × Fin M₁) → Bool := fun x2 hm =>
      enc₁ i hm.2 (fun j => (hm.1 j).2) && x2
    have hdet : condEntropy (P.map (fun m => ((X2fn m i, Yfn m i),
          (fun j : Fin i.1 => (X2fn m ⟨j.1, Nat.lt_trans j.2 i.2⟩, Yfn m ⟨j.1, Nat.lt_trans j.2 i.2⟩), m.1)))) =
        condEntropy (P.map (fun m => (X2fn m i,
          (fun j : Fin i.1 => (X2fn m ⟨j.1, Nat.lt_trans j.2 i.2⟩, Yfn m ⟨j.1, Nat.lt_trans j.2 i.2⟩), m.1)))) := by
      have heq : (fun m : Fin M₁ × Fin M₂ => ((X2fn m i, Yfn m i),
            (fun j : Fin i.1 => (X2fn m ⟨j.1, Nat.lt_trans j.2 i.2⟩, Yfn m ⟨j.1, Nat.lt_trans j.2 i.2⟩), m.1))) =
          fun m => ((X2fn m i, φ_y (X2fn m i)
            (fun j : Fin i.1 => (X2fn m ⟨j.1, Nat.lt_trans j.2 i.2⟩, Yfn m ⟨j.1, Nat.lt_trans j.2 i.2⟩), m.1)),
            (fun j : Fin i.1 => (X2fn m ⟨j.1, Nat.lt_trans j.2 i.2⟩, Yfn m ⟨j.1, Nat.lt_trans j.2 i.2⟩), m.1)) := by
        funext m; apply Prod.ext; apply Prod.ext
        · rfl
        · exact bmcY_eq_and enc₁ enc₂ m.1 m.2 i
        · rfl
      rw [heq]
      exact condEntropy_map_det_fst P (fun m => X2fn m i) _ φ_y
    rw [hdet]
    -- Drop `W₁` from conditioning: `H(X₂_i | X₂^{<i}, Y^{<i}, W₁) ≤ H(X₂_i | U_i)`!
    let φ₂ : (Fin i.1 → Bool × Bool) × Fin M₁ → (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun hm =>
      (fun j => (hm.1 j).1, fun j => (hm.1 j).2)
    have hdrop := condEntropy_map_le_of_factor P (fun m => X2fn m i)
      (fun m => (fun j : Fin i.1 => (X2fn m ⟨j.1, Nat.lt_trans j.2 i.2⟩, Yfn m ⟨j.1, Nat.lt_trans j.2 i.2⟩), m.1)) φ₂
    refine le_trans hdrop ?_
    change condEntropy (P.map (fun m => (X2fn m i, Ufn_i i m))) ≤ _
    rw [condEntropy_bool_eq_expect_binaryEntropy P (fun m => X2fn m i) (Ufn_i i)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    dsimp only [wU, BU]
    field_simp [hn_r.ne']
    exact le_rfl
  -- Bound 3 & 4: `U`-free bounds via time-sharing `Q ~ Unif(Fin n)`!
  -- First compute `EB`, `EBT`, `ET`, `E1TB` in terms of the time-shared distribution `P_Q := Unif(Fin n) × P`:
  let PQ : ProbDist (Fin n × (Fin M₁ × Fin M₂)) :=
    { pmf := fun im => (1 / (n : ℝ)) * P.pmf im.2
      nonneg := fun im => mul_nonneg (by positivity) (P.nonneg im.2)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, P.sum_one, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_r.ne'] }
  have hB3 : condEntropy (P.map (fun m => (Yfn m, m.2))) ≤
      (n : ℝ) * ((∑ u : U_t, wU u * BU u) *
        binaryEntropy ((∑ u : U_t, wU u * (BU u * TU u)) / (∑ u : U_t, wU u * BU u))) := by
    -- `H(Y^n | W₂) ≤ ∑_i H(Y_i | X₂_i) = n * H(Y_Q | X₂_Q, Q) ≤ n * H(Y_Q | X₂_Q)`!
    have hstep1 : condEntropy (P.map (fun m => (Yfn m, m.2))) ≤
        ∑ i : Fin n, condEntropy (P.map (fun m => (Yfn m i, X2fn m i))) := by
      rw [condEntropy_seq_chain_rule P Prod.snd n Yfn]
      refine Finset.sum_le_sum fun i _ => ?_
      exact condEntropy_map_le_of_factor P (fun m => Yfn m i)
        (fun m => (fun j : Fin i.1 => Yfn m ⟨j.1, Nat.lt_trans j.2 i.2⟩, m.2))
        (fun yw => enc₂ i yw.2 yw.1)
    have hstep2 : ∑ i : Fin n, condEntropy (P.map (fun m => (Yfn m i, X2fn m i))) =
        (n : ℝ) * condEntropy (PQ.map (fun im => (Yfn im.2 im.1, (X2fn im.2 im.1, im.1)))) := by
      -- Both equal `∑ i, H(Y_i | X₂_i)`!
      rw [condEntropy_bool_eq_expect_binaryEntropy PQ (fun im => Yfn im.2 im.1) (fun im => (X2fn im.2 im.1, im.1))]
      dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [condEntropy_bool_eq_expect_binaryEntropy P (fun m => Yfn m i) (fun m => X2fn m i)]
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : (PQ.map (fun im => (X2fn im.2 im.1, im.1))).pmf (b, i) =
          (1 / (n : ℝ)) * (P.map (fun m => X2fn m i)).pmf b := by
        simp only [ProbDist.map, PQ]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
            by_cases h : X2fn m i = b <;> simp [h]
        · intro i' _ hi'; exact Finset.sum_eq_zero fun m _ => by simp [hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (PQ.map (fun im => (Yfn im.2 im.1, (X2fn im.2 im.1, im.1)))).pmf (true, (b, i)) =
          (1 / (n : ℝ)) * (P.map (fun m => (Yfn m i, X2fn m i))).pmf (true, b) := by
        simp only [ProbDist.map, PQ]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
            by_cases h1 : Yfn m i = true <;> by_cases h2 : X2fn m i = b <;> simp [h1, h2]
        · intro i' _ hi'; exact Finset.sum_eq_zero fun m _ => by simp [hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [h1, h2]
      by_cases hb0 : (P.map (fun m => X2fn m i)).pmf b = 0
      · simp [hb0]
      · have hne : (1 / (n : ℝ)) * (P.map (fun m => X2fn m i)).pmf b ≠ 0 :=
          mul_ne_zero (one_div_ne_zero hn_r.ne') hb0
        simp only [hb0, hne, ↓reduceIte]
        rw [mul_div_mul_left _ _ (one_div_ne_zero hn_r.ne')]
        field_simp [hn_r.ne']
    have hstep3 : condEntropy (PQ.map (fun im => (Yfn im.2 im.1, (X2fn im.2 im.1, im.1)))) ≤
        condEntropy (PQ.map (fun im => (Yfn im.2 im.1, X2fn im.2 im.1))) :=
      condEntropy_map_le_of_factor PQ (fun im => Yfn im.2 im.1)
        (fun im => (X2fn im.2 im.1, im.1)) Prod.fst
    refine le_trans hstep1 (hstep2 ▸ mul_le_mul_of_nonneg_left (le_trans hstep3 ?_) hn_r.le)
    -- Evaluate `H(Y_Q | X₂_Q)` = `EB * h(EBT / EB)`!
    have hY_eq : (fun im : Fin n × (Fin M₁ × Fin M₂) => (Yfn im.2 im.1, X2fn im.2 im.1)) =
        fun im => (X1fn im.2 im.1 && X2fn im.2 im.1, X2fn im.2 im.1) := by
      funext im; exact Prod.ext (bmcY_eq_and enc₁ enc₂ im.2.1 im.2.2 im.1) rfl
    rw [hY_eq, condEntropy_bool_eq_expect_binaryEntropy PQ (fun im => X1fn im.2 im.1 && X2fn im.2 im.1)
      (fun im => X2fn im.2 im.1)]
    dsimp only
    rw [Fintype.sum_bool]
    have hfalse0 : (PQ.map (fun im => X2fn im.2 im.1)).pmf false *
        binaryEntropy (if (PQ.map (fun im => X2fn im.2 im.1)).pmf false = 0 then 0
          else (PQ.map (fun im => (X1fn im.2 im.1 && X2fn im.2 im.1, X2fn im.2 im.1))).pmf (true, false) /
            (PQ.map (fun im => X2fn im.2 im.1)).pmf false) = 0 := by
      have h0 : (PQ.map (fun im => (X1fn im.2 im.1 && X2fn im.2 im.1, X2fn im.2 im.1))).pmf (true, false) = 0 := by
        simp only [ProbDist.map]
        exact Finset.sum_eq_zero fun im _ => by
          simp only [Prod.mk.injEq, ite_eq_right_iff]; rintro ⟨h1, h2⟩; rw [h2, Bool.and_false] at h1; exact (Bool.false_ne_true h1).elim
      rw [h0, zero_div, ite_self, binaryEntropy_zero, mul_zero]
    rw [hfalse0, add_zero]
    -- Show `P_Q(X₂ = true) = ∑ wU * BU` and `P_Q(X₁ = false, X₂ = true) = ∑ wU * BU * TU`!
    have hEB : (PQ.map (fun im => X2fn im.2 im.1)).pmf true = ∑ u : U_t, wU u * BU u := by
      rw [Fintype.sum_sigma]
      simp only [ProbDist.map, PQ]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [wU, BU]
      have hterm : ∀ h : (Fin i.1 → Bool) × (Fin i.1 → Bool),
          1 / (n : ℝ) * (P.map (Ufn_i i)).pmf h *
            (if (P.map (Ufn_i i)).pmf h = 0 then 0
             else (P.map (fun m => (X2fn m i, Ufn_i i m))).pmf (true, h) / (P.map (Ufn_i i)).pmf h) =
          1 / (n : ℝ) * (P.map (fun m => (X2fn m i, Ufn_i i m))).pmf (true, h) := fun h => by
        by_cases h0 : (P.map (Ufn_i i)).pmf h = 0
        · simp only [h0, mul_zero, zero_mul, ↓reduceIte]
          have h1 : (P.map (fun m => (X2fn m i, Ufn_i i m))).pmf (true, h) = 0 := by
            simp only [ProbDist.map] at h0 ⊢
            exact Finset.sum_eq_zero fun m _ => by
              split_ifs with hm
              · have := (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ => by
                  split_ifs <;> [exact P.nonneg m'; exact le_rfl])).mp h0 m (Finset.mem_univ m)
                simpa [(Prod.mk.inj hm).2] using this
              · rfl
          rw [h1, mul_zero]
        · simp only [h0, ↓reduceIte]; field_simp [h0]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [show (∑ x : Fin M₁ × Fin M₂, if X2fn x i = true then 1 / (n : ℝ) * P.pmf x else 0) =
          1 / (n : ℝ) * ∑ x : Fin M₁ × Fin M₂, if X2fn x i = true then P.pmf x else 0 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring]
      congr 1
      simp only [ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (Ufn_i i m)]
      · simp
      · intro h _ hh; simp [Ne.symm hh]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hEBT : (PQ.map (fun im => (X1fn im.2 im.1, X2fn im.2 im.1))).pmf (false, true) =
        ∑ u : U_t, wU u * (BU u * TU u) := by
      rw [Fintype.sum_sigma]
      simp only [ProbDist.map, PQ]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [wU, BU, TU]
      have hterm : ∀ h : (Fin i.1 → Bool) × (Fin i.1 → Bool),
          1 / (n : ℝ) * (P.map (Ufn_i i)).pmf h *
            ((if (P.map (Ufn_i i)).pmf h = 0 then 0
              else (P.map (fun m => (X2fn m i, Ufn_i i m))).pmf (true, h) / (P.map (Ufn_i i)).pmf h) *
             (if (P.map (Ufn_i i)).pmf h = 0 then 0
              else (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) / (P.map (Ufn_i i)).pmf h)) =
          1 / (n : ℝ) * (P.map (fun m => (X1fn m i, X2fn m i, Ufn_i i m))).pmf (false, true, h) := fun h => by
        have hind := bmc_cond_indep_at_step hM₁ hM₂ enc₁ enc₂ i h false true
        by_cases h0 : (P.map (Ufn_i i)).pmf h = 0
        · simp only [h0, mul_zero, ↓reduceIte]
          have h1 : (P.map (fun m => (X1fn m i, X2fn m i, Ufn_i i m))).pmf (false, true, h) = 0 := by
            simp only [ProbDist.map] at h0 ⊢
            exact Finset.sum_eq_zero fun m _ => by
              split_ifs with hm
              · have := (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ => by
                  split_ifs <;> [exact P.nonneg m'; exact le_rfl])).mp h0 m (Finset.mem_univ m)
                simpa [(Prod.mk.inj (Prod.mk.inj hm).2).2] using this
              · rfl
          rw [h1, mul_zero]
        · simp only [h0, ↓reduceIte]
          field_simp [h0]
          linarith
      simp_rw [hterm, ← Finset.mul_sum]
      rw [show (∑ x : Fin M₁ × Fin M₂, if (X1fn x i, X2fn x i) = (false, true) then 1 / (n : ℝ) * P.pmf x else 0) =
          1 / (n : ℝ) * ∑ x : Fin M₁ × Fin M₂, if (X1fn x i, X2fn x i) = (false, true) then P.pmf x else 0 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring]
      congr 1
      simp only [ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (Ufn_i i m)]
      · simp
      · intro h _ hh; simp [Ne.symm hh]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_y : (PQ.map (fun im => (X1fn im.2 im.1 && X2fn im.2 im.1, X2fn im.2 im.1))).pmf (true, true) +
        (PQ.map (fun im => (X1fn im.2 im.1, X2fn im.2 im.1))).pmf (false, true) =
        (PQ.map (fun im => X2fn im.2 im.1)).pmf true := by
      simp only [ProbDist.map, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun im _ => ?_
      rcases Bool.eq_false_or_eq_true (X1fn im.2 im.1) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (X2fn im.2 im.1) with h2 | h2 <;> simp [h1, h2]
    simp only [hEB]
    by_cases h0 : ∑ u : U_t, wU u * BU u = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [← hEBT]
      have hcompl : (PQ.map (fun im => (X1fn im.2 im.1 && X2fn im.2 im.1, X2fn im.2 im.1))).pmf (true, true) /
          (∑ u : U_t, wU u * BU u) =
          1 - (PQ.map (fun im => (X1fn im.2 im.1, X2fn im.2 im.1))).pmf (false, true) /
            (∑ u : U_t, wU u * BU u) := by
        rw [← hEB]; field_simp [hEB ▸ h0]; linarith [hsum_y]
      rw [hcompl, ← binaryEntropy_symm]
  have hB4 : condEntropy (P.map (fun m => (Yfn m, m.1))) ≤
      (n : ℝ) * ((1 - ∑ u : U_t, wU u * TU u) *
        binaryEntropy ((∑ u : U_t, wU u * ((1 - TU u) * BU u)) / (1 - ∑ u : U_t, wU u * TU u))) := by
    have hstep1 : condEntropy (P.map (fun m => (Yfn m, m.1))) ≤
        ∑ i : Fin n, condEntropy (P.map (fun m => (Yfn m i, X1fn m i))) := by
      rw [condEntropy_seq_chain_rule P Prod.fst n Yfn]
      refine Finset.sum_le_sum fun i _ => ?_
      exact condEntropy_map_le_of_factor P (fun m => Yfn m i)
        (fun m => (fun j : Fin i.1 => Yfn m ⟨j.1, Nat.lt_trans j.2 i.2⟩, m.1))
        (fun yw => enc₁ i yw.2 yw.1)
    have hstep2 : ∑ i : Fin n, condEntropy (P.map (fun m => (Yfn m i, X1fn m i))) =
        (n : ℝ) * condEntropy (PQ.map (fun im => (Yfn im.2 im.1, (X1fn im.2 im.1, im.1)))) := by
      rw [condEntropy_bool_eq_expect_binaryEntropy PQ (fun im => Yfn im.2 im.1) (fun im => (X1fn im.2 im.1, im.1))]
      dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [condEntropy_bool_eq_expect_binaryEntropy P (fun m => Yfn m i) (fun m => X1fn m i)]
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : (PQ.map (fun im => (X1fn im.2 im.1, im.1))).pmf (a, i) =
          (1 / (n : ℝ)) * (P.map (fun m => X1fn m i)).pmf a := by
        simp only [ProbDist.map, PQ]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
            by_cases h : X1fn m i = a <;> simp [h]
        · intro i' _ hi'; exact Finset.sum_eq_zero fun m _ => by simp [hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (PQ.map (fun im => (Yfn im.2 im.1, (X1fn im.2 im.1, im.1)))).pmf (true, (a, i)) =
          (1 / (n : ℝ)) * (P.map (fun m => (Yfn m i, X1fn m i))).pmf (true, a) := by
        simp only [ProbDist.map, PQ]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
            by_cases h1 : Yfn m i = true <;> by_cases h2 : X1fn m i = a <;> simp [h1, h2]
        · intro i' _ hi'; exact Finset.sum_eq_zero fun m _ => by simp [hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [h1, h2]
      by_cases ha0 : (P.map (fun m => X1fn m i)).pmf a = 0
      · simp [ha0]
      · have hne : (1 / (n : ℝ)) * (P.map (fun m => X1fn m i)).pmf a ≠ 0 :=
          mul_ne_zero (one_div_ne_zero hn_r.ne') ha0
        simp only [ha0, hne, ↓reduceIte]
        rw [mul_div_mul_left _ _ (one_div_ne_zero hn_r.ne')]
        field_simp [hn_r.ne']
    have hstep3 : condEntropy (PQ.map (fun im => (Yfn im.2 im.1, (X1fn im.2 im.1, im.1)))) ≤
        condEntropy (PQ.map (fun im => (Yfn im.2 im.1, X1fn im.2 im.1))) :=
      condEntropy_map_le_of_factor PQ (fun im => Yfn im.2 im.1)
        (fun im => (X1fn im.2 im.1, im.1)) Prod.fst
    refine le_trans hstep1 (hstep2 ▸ mul_le_mul_of_nonneg_left (le_trans hstep3 ?_) hn_r.le)
    have hY_eq : (fun im : Fin n × (Fin M₁ × Fin M₂) => (Yfn im.2 im.1, X1fn im.2 im.1)) =
        fun im => (X1fn im.2 im.1 && X2fn im.2 im.1, X1fn im.2 im.1) := by
      funext im; exact Prod.ext (bmcY_eq_and enc₁ enc₂ im.2.1 im.2.2 im.1) rfl
    rw [hY_eq, condEntropy_bool_eq_expect_binaryEntropy PQ (fun im => X1fn im.2 im.1 && X2fn im.2 im.1)
      (fun im => X1fn im.2 im.1)]
    dsimp only
    rw [Fintype.sum_bool]
    have hfalse0 : (PQ.map (fun im => X1fn im.2 im.1)).pmf false *
        binaryEntropy (if (PQ.map (fun im => X1fn im.2 im.1)).pmf false = 0 then 0
          else (PQ.map (fun im => (X1fn im.2 im.1 && X2fn im.2 im.1, X1fn im.2 im.1))).pmf (true, false) /
            (PQ.map (fun im => X1fn im.2 im.1)).pmf false) = 0 := by
      have h0 : (PQ.map (fun im => (X1fn im.2 im.1 && X2fn im.2 im.1, X1fn im.2 im.1))).pmf (true, false) = 0 := by
        simp only [ProbDist.map]
        exact Finset.sum_eq_zero fun im _ => by
          simp only [Prod.mk.injEq, ite_eq_right_iff]; rintro ⟨h1, h2⟩; rw [h2, Bool.false_and] at h1; exact (Bool.false_ne_true h1).elim
      rw [h0, zero_div, ite_self, binaryEntropy_zero, mul_zero]
    rw [hfalse0, add_zero]
    have h1ET : (PQ.map (fun im => X1fn im.2 im.1)).pmf true = 1 - ∑ u : U_t, wU u * TU u := by
      have hET : (PQ.map (fun im => X1fn im.2 im.1)).pmf false = ∑ u : U_t, wU u * TU u := by
        rw [Fintype.sum_sigma]
        simp only [ProbDist.map, PQ]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [wU, TU]
        have hterm : ∀ h : (Fin i.1 → Bool) × (Fin i.1 → Bool),
            1 / (n : ℝ) * (P.map (Ufn_i i)).pmf h *
              (if (P.map (Ufn_i i)).pmf h = 0 then 0
               else (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) / (P.map (Ufn_i i)).pmf h) =
            1 / (n : ℝ) * (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) := fun h => by
          by_cases h0 : (P.map (Ufn_i i)).pmf h = 0
          · simp only [h0, mul_zero, zero_mul, ↓reduceIte]
            have h1 : (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) = 0 := by
              simp only [ProbDist.map] at h0 ⊢
              exact Finset.sum_eq_zero fun m _ => by
                split_ifs with hm
                · have := (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ => by
                    split_ifs <;> [exact P.nonneg m'; exact le_rfl])).mp h0 m (Finset.mem_univ m)
                  simpa [(Prod.mk.inj hm).2] using this
                · rfl
            rw [h1, mul_zero]
          · simp only [h0, ↓reduceIte]; field_simp [h0]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [show (∑ x : Fin M₁ × Fin M₂, if X1fn x i = false then 1 / (n : ℝ) * P.pmf x else 0) =
            1 / (n : ℝ) * ∑ x : Fin M₁ × Fin M₂, if X1fn x i = false then P.pmf x else 0 by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring]
        congr 1
        simp only [ProbDist.map]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_eq_single (Ufn_i i m)]
        · simp
        · intro h _ hh; simp [Ne.symm hh]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs := (PQ.map (fun im => X1fn im.2 im.1)).sum_one
      rw [Fintype.sum_bool] at hs
      linarith
    have hE1TB : (PQ.map (fun im => (X1fn im.2 im.1 && X2fn im.2 im.1, X1fn im.2 im.1))).pmf (true, true) =
        ∑ u : U_t, wU u * ((1 - TU u) * BU u) := by
      rw [Fintype.sum_sigma]
      simp only [ProbDist.map, PQ]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [wU, BU, TU]
      have hterm : ∀ h : (Fin i.1 → Bool) × (Fin i.1 → Bool),
          1 / (n : ℝ) * (P.map (Ufn_i i)).pmf h *
            ((1 - if (P.map (Ufn_i i)).pmf h = 0 then 0
              else (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) / (P.map (Ufn_i i)).pmf h) *
             (if (P.map (Ufn_i i)).pmf h = 0 then 0
              else (P.map (fun m => (X2fn m i, Ufn_i i m))).pmf (true, h) / (P.map (Ufn_i i)).pmf h)) =
          1 / (n : ℝ) * (P.map (fun m => (X1fn m i, X2fn m i, Ufn_i i m))).pmf (true, true, h) := fun h => by
        have hind := bmc_cond_indep_at_step hM₁ hM₂ enc₁ enc₂ i h true true
        by_cases h0 : (P.map (Ufn_i i)).pmf h = 0
        · simp only [h0, mul_zero, ↓reduceIte]
          have h1 : (P.map (fun m => (X1fn m i, X2fn m i, Ufn_i i m))).pmf (true, true, h) = 0 := by
            simp only [ProbDist.map] at h0 ⊢
            exact Finset.sum_eq_zero fun m _ => by
              split_ifs with hm
              · have := (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ => by
                  split_ifs <;> [exact P.nonneg m'; exact le_rfl])).mp h0 m (Finset.mem_univ m)
                simpa [(Prod.mk.inj (Prod.mk.inj hm).2).2] using this
              · rfl
          rw [h1, mul_zero]
        · simp only [h0, ↓reduceIte]
          have hsum1 : (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (true, h) +
              (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) = (P.map (Ufn_i i)).pmf h := by
            simp only [ProbDist.map, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rcases Bool.eq_false_or_eq_true (X1fn m i) with h1 | h1 <;> simp [h1]
          have h1sub : 1 - (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (false, h) / (P.map (Ufn_i i)).pmf h =
              (P.map (fun m => (X1fn m i, Ufn_i i m))).pmf (true, h) / (P.map (Ufn_i i)).pmf h := by
            field_simp [h0]; linarith
          rw [h1sub]
          field_simp [h0]
          linarith
      simp_rw [hterm, ← Finset.mul_sum]
      rw [show (∑ x : Fin M₁ × Fin M₂, if (X1fn x i && X2fn x i, X1fn x i) = (true, true) then 1 / (n : ℝ) * P.pmf x else 0) =
          1 / (n : ℝ) * ∑ x : Fin M₁ × Fin M₂, if (X1fn x i && X2fn x i, X1fn x i) = (true, true) then P.pmf x else 0 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring]
      congr 1
      simp only [ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (Ufn_i i m)]
      · rcases Bool.eq_false_or_eq_true (X1fn m i) with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (X2fn m i) with h2 | h2 <;> simp [h1, h2]
      · intro h _ hh; simp [Ne.symm hh]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [h1ET, hE1TB]
    by_cases h0 : 1 - ∑ u : U_t, wU u * TU u = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, le_rfl]
  -- Step 4: Construct the witness point `(R₁', R₂') ∈ R_genie` within `δ` of `(R₁, R₂)`!
  let R₁' : ℝ := max 0 (min (∑ u : U_t, wU u * (BU u * binaryEntropy (TU u)))
    ((∑ u : U_t, wU u * BU u) *
      binaryEntropy ((∑ u : U_t, wU u * (BU u * TU u)) / (∑ u : U_t, wU u * BU u))))
  let R₂' : ℝ := max 0 (min (∑ u : U_t, wU u * binaryEntropy (BU u))
    ((1 - ∑ u : U_t, wU u * TU u) *
      binaryEntropy ((∑ u : U_t, wU u * ((1 - TU u) * BU u)) / (1 - ∑ u : U_t, wU u * TU u))))
  let p' : ℝ × ℝ := (min R₁ R₁', min R₂ R₂')
  have hp'_mem : p' ∈ R_genie := by
    let eU := Fintype.equivFin U_t
    refine ⟨le_min hR₁ (le_max_left _ _), le_min hR₂ (le_max_left _ _),
      Fintype.card U_t, fun i => wU (eU.symm i), fun i => TU (eU.symm i), fun i => BU (eU.symm i),
      fun i => hwU_nn _, (Fintype.sum_equiv eU.symm _ _ fun _ => rfl).trans hwU_sum,
      fun i => hTU_bd _, fun i => hBU_bd _, ?_, ?_⟩
    · have hs1 : ∑ i : Fin (Fintype.card U_t), wU (eU.symm i) * (BU (eU.symm i) * binaryEntropy (TU (eU.symm i))) =
          ∑ u : U_t, wU u * (BU u * binaryEntropy (TU u)) :=
        Fintype.sum_equiv eU.symm _ _ fun _ => rfl
      have hs2 : ∑ i : Fin (Fintype.card U_t), wU (eU.symm i) * BU (eU.symm i) = ∑ u : U_t, wU u * BU u :=
        Fintype.sum_equiv eU.symm _ _ fun _ => rfl
      have hs3 : ∑ i : Fin (Fintype.card U_t), wU (eU.symm i) * (BU (eU.symm i) * TU (eU.symm i)) =
          ∑ u : U_t, wU u * (BU u * TU u) :=
        Fintype.sum_equiv eU.symm _ _ fun _ => rfl
      rw [hs1, hs2, hs3]
      refine le_trans (min_le_right _ _) (max_le ?_ le_rfl)
      exact le_min
        (Finset.sum_nonneg fun u _ => mul_nonneg (hwU_nn u) (mul_nonneg (hBU_bd u).1 (binaryEntropy_nonneg_unit (hTU_bd u).1 (hTU_bd u).2)))
        (mul_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hwU_nn u) (hBU_bd u).1) (by
          by_cases h0 : ∑ u : U_t, wU u * BU u = 0
          · simp [h0, binaryEntropy_zero]
          · have hpos : 0 < ∑ u : U_t, wU u * BU u :=
              lt_of_le_of_ne (Finset.sum_nonneg fun u _ => mul_nonneg (hwU_nn u) (hBU_bd u).1) (Ne.symm h0)
            apply binaryEntropy_nonneg_unit
            · exact div_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hwU_nn u) (mul_nonneg (hBU_bd u).1 (hTU_bd u).1)) hpos.le
            · rw [div_le_one hpos]; refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
                (by nlinarith [(hBU_bd u).1, (hTU_bd u).2]) (hwU_nn u)))
    · have hs1 : ∑ i : Fin (Fintype.card U_t), wU (eU.symm i) * binaryEntropy (BU (eU.symm i)) =
          ∑ u : U_t, wU u * binaryEntropy (BU u) :=
        Fintype.sum_equiv eU.symm _ _ fun _ => rfl
      have hs2 : ∑ i : Fin (Fintype.card U_t), wU (eU.symm i) * TU (eU.symm i) = ∑ u : U_t, wU u * TU u :=
        Fintype.sum_equiv eU.symm _ _ fun _ => rfl
      have hs3 : ∑ i : Fin (Fintype.card U_t), wU (eU.symm i) * ((1 - TU (eU.symm i)) * BU (eU.symm i)) =
          ∑ u : U_t, wU u * ((1 - TU u) * BU u) :=
        Fintype.sum_equiv eU.symm _ _ fun _ => rfl
      rw [hs1, hs2, hs3]
      refine le_trans (min_le_right _ _) (max_le ?_ le_rfl)
      have h1T_nn : 0 ≤ 1 - ∑ u : U_t, wU u * TU u := by
        have hle : ∑ u : U_t, wU u * TU u ≤ ∑ u : U_t, wU u :=
          Finset.sum_le_sum fun u _ => mul_le_of_le_one_right (hwU_nn u) (hTU_bd u).2
        linarith [hwU_sum]
      exact le_min
        (Finset.sum_nonneg fun u _ => mul_nonneg (hwU_nn u) (binaryEntropy_nonneg_unit (hBU_bd u).1 (hBU_bd u).2))
        (mul_nonneg h1T_nn (by
          by_cases h0 : 1 - ∑ u : U_t, wU u * TU u = 0
          · simp [h0, binaryEntropy_zero]
          · have hpos : 0 < 1 - ∑ u : U_t, wU u * TU u := lt_of_le_of_ne h1T_nn (Ne.symm h0)
            apply binaryEntropy_nonneg_unit
            · exact div_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hwU_nn u)
                (mul_nonneg (sub_nonneg.mpr (hTU_bd u).2) (hBU_bd u).1)) hpos.le
            · rw [div_le_one hpos]
              calc ∑ u : U_t, wU u * ((1 - TU u) * BU u)
                  ≤ ∑ u : U_t, wU u * (1 - TU u) := Finset.sum_le_sum fun u _ =>
                      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sub_nonneg.mpr (hTU_bd u).2) (hBU_bd u).2) (hwU_nn u)
                _ = 1 - ∑ u : U_t, wU u * TU u := by
                    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hwU_sum]))
  -- Show `dist p' (R₁, R₂) < δ`:
  have hlogM1_ge : (n : ℝ) * R₁ - 1 ≤ log2 (M₁ : ℝ) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.one_le_rpow one_le_two (mul_nonneg hn_r.le hR₁)
    have hM_ge : (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 ≤ (M₁ : ℝ) := by
      have hf := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R₁))
      have hmax : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) ≤ (M₁ : ℝ) := by
        exact_mod_cast Nat.le_max_right 1 _
      have h1le : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
      linarith
    have hlog := Real.log_le_log (by positivity) hM_ge
    unfold log2
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow zero_lt_two] at hlog
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [le_div_iff₀ hl2]
    linarith
  have hlogM1_le : log2 (M₁ : ℝ) ≤ (n : ℝ) * R₁ := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.one_le_rpow one_le_two (mul_nonneg hn_r.le hR₁)
    have hM_le : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
      dsimp only [M₁]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le hpow (Nat.floor_le (by positivity))
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hM₁) hM_le
    unfold log2
    rw [Real.log_rpow zero_lt_two] at hlog
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]; linarith
  have hlogM2_ge : (n : ℝ) * R₂ - 1 ≤ log2 (M₂ : ℝ) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := Real.one_le_rpow one_le_two (mul_nonneg hn_r.le hR₂)
    have hM_ge : (2 : ℝ) ^ ((n : ℝ) * R₂) / 2 ≤ (M₂ : ℝ) := by
      have hf := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R₂))
      have hmax : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)) : ℝ) ≤ (M₂ : ℝ) := by
        exact_mod_cast Nat.le_max_right 1 _
      have h1le : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂
      linarith
    have hlog := Real.log_le_log (by positivity) hM_ge
    unfold log2
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow zero_lt_two] at hlog
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [le_div_iff₀ hl2]; linarith
  have hlogM2_le : log2 (M₂ : ℝ) ≤ (n : ℝ) * R₂ := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := Real.one_le_rpow one_le_two (mul_nonneg hn_r.le hR₂)
    have hM_le : (M₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := by
      dsimp only [M₂]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le hpow (Nat.floor_le (by positivity))
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hM₂) hM_le
    unfold log2
    rw [Real.log_rpow zero_lt_two] at hlog
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]; linarith
  have hR1_gap : R₁ - R₁' < δ := by
    have hlogM1_nn : 0 ≤ log2 (M₁ : ℝ) := by
      unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₁)) (Real.log_pos one_lt_two).le
    have hpe1_nn := estErrorProb_nonneg P₁ g₁
    have hpe1_1 : estErrorProb P₁ g₁ ≤ 1 := hpe1_le.trans ((min_le_left _ _).trans (by norm_num))
    have hce1 : condEntropy P₁ ≤ 1 + ε * ((n : ℝ) * R₁) := by
      calc condEntropy P₁
          ≤ binaryEntropy (estErrorProb P₁ g₁) + estErrorProb P₁ g₁ * log2 (Fintype.card (Fin M₁) : ℝ) := hFano1
        _ ≤ 1 + ε * ((n : ℝ) * R₁) := by
            rw [Fintype.card_fin]
            exact add_le_add (hbe_le_one _ hpe1_nn hpe1_1)
              (mul_le_mul hpe1_le hlogM1_le hlogM1_nn hε.le)
    have hY_ge : (n : ℝ) * R₁ - 2 - ε * ((n : ℝ) * R₁) ≤ condEntropy (P.map (fun m => (Yfn m, m.2))) := by
      linarith [hH_Y_given_W2, hlogM1_ge, hce1]
    have hnR1' : (n : ℝ) * R₁ - 2 - ε * ((n : ℝ) * R₁) ≤ (n : ℝ) * R₁' := by
      have hmin_ge : (n : ℝ) * R₁ - 2 - ε * ((n : ℝ) * R₁) ≤
          (n : ℝ) * min (∑ u : U_t, wU u * (BU u * binaryEntropy (TU u)))
            ((∑ u : U_t, wU u * BU u) *
              binaryEntropy ((∑ u : U_t, wU u * (BU u * TU u)) / (∑ u : U_t, wU u * BU u))) := by
        rw [mul_min_of_nonneg _ _ hn_r.le]
        exact le_min (hY_ge.trans hB1) (hY_ge.trans hB3)
      exact hmin_ge.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hn_r.le)
    have hεR1 : ε * R₁ ≤ δ / 4 := by
      have hε2 : ε ≤ δ / (4 * (R₁ + R₂ + 2)) := min_le_right _ _
      calc ε * R₁ ≤ (δ / (4 * (R₁ + R₂ + 2))) * R₁ := mul_le_mul_of_nonneg_right hε2 hR₁
        _ = (δ / 4) * (R₁ / (R₁ + R₂ + 2)) := by field_simp [(by linarith : R₁ + R₂ + 2 ≠ 0)]
        _ ≤ (δ / 4) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
        _ = δ / 4 := mul_one _
    have hdiv : R₁ - R₁' ≤ 2 / (n : ℝ) + ε * R₁ := by
      have := (le_div_iff₀' hn_r).mpr (show (n : ℝ) * (R₁ - R₁') ≤ 2 + ε * ((n : ℝ) * R₁) by linarith)
      rw [add_div, mul_comm ε, mul_assoc, mul_div_cancel_left₀ _ hn_r.ne'] at this
      linarith
    have h2n : (2 : ℝ) / (n : ℝ) < δ / 4 := by linarith [show (4 : ℝ) / (n : ℝ) = 2 * ((2 : ℝ) / (n : ℝ)) by ring]
    linarith [h2n, hεR1]
  have hR2_gap : R₂ - R₂' < δ := by
    have hlogM2_nn : 0 ≤ log2 (M₂ : ℝ) := by
      unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₂)) (Real.log_pos one_lt_two).le
    have hpe2_nn := estErrorProb_nonneg P₂ g₂
    have hpe2_1 : estErrorProb P₂ g₂ ≤ 1 := hpe2_le.trans ((min_le_left _ _).trans (by norm_num))
    have hce2 : condEntropy P₂ ≤ 1 + ε * ((n : ℝ) * R₂) := by
      calc condEntropy P₂
          ≤ binaryEntropy (estErrorProb P₂ g₂) + estErrorProb P₂ g₂ * log2 (Fintype.card (Fin M₂) : ℝ) := hFano2
        _ ≤ 1 + ε * ((n : ℝ) * R₂) := by
            rw [Fintype.card_fin]
            exact add_le_add (hbe_le_one _ hpe2_nn hpe2_1)
              (mul_le_mul hpe2_le hlogM2_le hlogM2_nn hε.le)
    have hY_ge : (n : ℝ) * R₂ - 2 - ε * ((n : ℝ) * R₂) ≤ condEntropy (P.map (fun m => (Yfn m, m.1))) := by
      linarith [hH_Y_given_W1, hlogM2_ge, hce2]
    have hnR2' : (n : ℝ) * R₂ - 2 - ε * ((n : ℝ) * R₂) ≤ (n : ℝ) * R₂' := by
      have hmin_ge : (n : ℝ) * R₂ - 2 - ε * ((n : ℝ) * R₂) ≤
          (n : ℝ) * min (∑ u : U_t, wU u * binaryEntropy (BU u))
            ((1 - ∑ u : U_t, wU u * TU u) *
              binaryEntropy ((∑ u : U_t, wU u * ((1 - TU u) * BU u)) / (1 - ∑ u : U_t, wU u * TU u))) := by
        rw [mul_min_of_nonneg _ _ hn_r.le]
        exact le_min ((hY_ge.trans hH_Y_le_X2Y).trans hB2) (hY_ge.trans hB4)
      exact hmin_ge.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hn_r.le)
    have hεR2 : ε * R₂ ≤ δ / 4 := by
      have hε2 : ε ≤ δ / (4 * (R₁ + R₂ + 2)) := min_le_right _ _
      calc ε * R₂ ≤ (δ / (4 * (R₁ + R₂ + 2))) * R₂ := mul_le_mul_of_nonneg_right hε2 hR₂
        _ = (δ / 4) * (R₂ / (R₁ + R₂ + 2)) := by field_simp [(by linarith : R₁ + R₂ + 2 ≠ 0)]
        _ ≤ (δ / 4) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
        _ = δ / 4 := mul_one _
    have hdiv : R₂ - R₂' ≤ 2 / (n : ℝ) + ε * R₂ := by
      have := (le_div_iff₀' hn_r).mpr (show (n : ℝ) * (R₂ - R₂') ≤ 2 + ε * ((n : ℝ) * R₂) by linarith)
      rw [add_div, mul_comm ε, mul_assoc, mul_div_cancel_left₀ _ hn_r.ne'] at this
      linarith
    have h2n : (2 : ℝ) / (n : ℝ) < δ / 4 := by linarith [show (4 : ℝ) / (n : ℝ) = 2 * ((2 : ℝ) / (n : ℝ)) by ring]
    linarith [h2n, hεR2]
  refine ⟨p', hp'_mem, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · dsimp only [p']; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    rcases le_total R₁ R₁' with h | h
    · rw [min_eq_left h, sub_self]; exact hδ
    · rw [min_eq_right h]; exact hR1_gap
  · dsimp only [p']; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    rcases le_total R₂ R₂' with h | h
    · rw [min_eq_left h, sub_self]; exact hδ
    · rw [min_eq_right h]; exact hR2_gap

end InfoTheory.PaperProofs.BinaryMultiplierTwcConverse
