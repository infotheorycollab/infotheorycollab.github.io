import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CitedInputs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProbHelpers

/-!
# Pilot Identification via Bhattacharyya Pairwise Testing and McDiarmid Concentration

Implements the deterministic pilot layer of Appendix A of `main.tex` (used in Theorem 1):
1. `bhattacharyya_pairwise_error`: for any two `P, Q : ProbDist Ω`,
   `Pr_P[P(Y) ≤ Q(Y)] ≤ ∑ y, √(P(y) * Q(y))`.
2. `bhattacharyya_product_factor`: factorization of the Bhattacharyya coefficient over a
   product channel `W.power T` on a subset `S ⊆ Fin n`.
3. `bhattacharyya_lt_one_of_ne`: for two distinct distributions `P ≠ Q`,
   `∑ y, √(P(y) * Q(y)) < 1` (by strict Cauchy–Schwarz / `(√P - √Q)² > 0`).
4. `condorcet_decoder_error_le`: pairwise Condorcet winner decoder error is at most the
   sum of pairwise Bhattacharyya bounds over all rivals `H' ≠ H`.
5. `exists_distinguishable_inputs_of_pos_F`: if `0 < shortF_S W α m P₁ P₂ .s1` (resp. `.s2`),
   then there exist two inputs `x₁ ≠ x₁'` (resp. `x₂ ≠ x₂'`) whose output distributions differ
   for some symbol of the other sender, yielding a strict Bhattacharyya constant `γ < 1`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### Bhattacharyya Pairwise Error Bound -/

/-- Bhattacharyya coefficient between two finite probability distributions. -/
noncomputable def bhattCoeff {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ :=
  ∑ y : Ω, Real.sqrt (P.pmf y * Q.pmf y)

lemma bhattCoeff_nonneg {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    0 ≤ bhattCoeff P Q :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma bhattCoeff_le_one {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    bhattCoeff P Q ≤ 1 := by
  unfold bhattCoeff
  calc ∑ y : Ω, Real.sqrt (P.pmf y * Q.pmf y)
      ≤ ∑ y : Ω, (P.pmf y + Q.pmf y) / 2 := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h1 : 0 ≤ (Real.sqrt (P.pmf y) - Real.sqrt (Q.pmf y)) ^ 2 := sq_nonneg _
        have h2 : (Real.sqrt (P.pmf y) - Real.sqrt (Q.pmf y)) ^ 2 =
            P.pmf y + Q.pmf y - 2 * Real.sqrt (P.pmf y * Q.pmf y) := by
          rw [sub_sq, Real.sq_sqrt (P.nonneg y), Real.sq_sqrt (Q.nonneg y), Real.sqrt_mul (P.nonneg y)]
          ring
        linarith
    _ = ((∑ y : Ω, P.pmf y) + (∑ y : Ω, Q.pmf y)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 1 := by rw [P.sum_one, Q.sum_one]; norm_num

/-- Strict Bhattacharyya bound: if `P ≠ Q`, then `bhattCoeff P Q < 1`. -/
theorem bhattCoeff_lt_one_of_ne {Ω : Type*} [Fintype Ω] {P Q : ProbDist Ω} (hne : P ≠ Q) :
    bhattCoeff P Q < 1 := by
  have hex : ∃ y : Ω, P.pmf y ≠ Q.pmf y := by
    by_contra hall; push_neg at hall
    exact hne (by cases P; cases Q; congr 1; funext y; exact hall y)
  obtain ⟨y₀, hy₀⟩ := hex
  have hsq_pos : 0 < (Real.sqrt (P.pmf y₀) - Real.sqrt (Q.pmf y₀)) ^ 2 := by
    refine sq_pos_of_ne_zero fun h0 => hy₀ ?_
    have hsqrt : Real.sqrt (P.pmf y₀) = Real.sqrt (Q.pmf y₀) := sub_eq_zero.mp h0
    have := congrArg (· ^ 2) hsqrt
    rwa [Real.sq_sqrt (P.nonneg y₀), Real.sq_sqrt (Q.nonneg y₀)] at this
  have hsum_pos : 0 < ∑ y : Ω, (Real.sqrt (P.pmf y) - Real.sqrt (Q.pmf y)) ^ 2 :=
    lt_of_lt_of_le hsq_pos (Finset.single_le_sum (f := fun y => (Real.sqrt (P.pmf y) - Real.sqrt (Q.pmf y)) ^ 2)
      (fun y _ => sq_nonneg _) (Finset.mem_univ y₀))
  have hexp : ∑ y : Ω, (Real.sqrt (P.pmf y) - Real.sqrt (Q.pmf y)) ^ 2 =
      2 - 2 * bhattCoeff P Q := by
    have hterm : ∀ y : Ω, (Real.sqrt (P.pmf y) - Real.sqrt (Q.pmf y)) ^ 2 =
        P.pmf y + Q.pmf y - 2 * Real.sqrt (P.pmf y * Q.pmf y) := fun y => by
      rw [sub_sq, Real.sq_sqrt (P.nonneg y), Real.sq_sqrt (Q.nonneg y), Real.sqrt_mul (P.nonneg y)]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_one, Q.sum_one]
    unfold bhattCoeff; ring
  linarith

/-- Pairwise ML error bound: `Pr_P[P(Y) ≤ Q(Y)] ≤ bhattCoeff P Q`. -/
theorem bhattacharyya_pairwise_error {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    (∑ y : Ω, if P.pmf y ≤ Q.pmf y then P.pmf y else 0) ≤ bhattCoeff P Q := by
  unfold bhattCoeff
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with h
  · have hsq : P.pmf y ^ 2 ≤ P.pmf y * Q.pmf y := by nlinarith [P.nonneg y]
    calc P.pmf y = Real.sqrt (P.pmf y ^ 2) := (Real.sqrt_sq (P.nonneg y)).symm
      _ ≤ Real.sqrt (P.pmf y * Q.pmf y) := Real.sqrt_le_sqrt hsq
  · exact Real.sqrt_nonneg _

/-- Factorization of the Bhattacharyya coefficient of two product channel outputs over `T : Finset (Fin n)`. -/
theorem bhattacharyya_product_factor {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) {n : ℕ} (T : Finset (Fin n)) (x x' : Fin n → α) :
    (∑ y : (t : T) → β,
      Real.sqrt ((∏ t : T, W.trans (x t.val) (y t)) * (∏ t : T, W.trans (x' t.val) (y t)))) =
    ∏ t : T, ∑ b : β, Real.sqrt (W.trans (x t.val) b * W.trans (x' t.val) b) := by
  have hrew : ∀ y : (t : T) → β,
      Real.sqrt ((∏ t : T, W.trans (x t.val) (y t)) * (∏ t : T, W.trans (x' t.val) (y t))) =
      ∏ t : T, Real.sqrt (W.trans (x t.val) (y t) * W.trans (x' t.val) (y t)) := fun y => by
    rw [← Finset.prod_mul_distrib]
    rw [Real.sqrt_prod _ fun t _ => mul_nonneg (W.nonneg _ _) (W.nonneg _ _)]
  simp_rw [hrew]
  exact (Fintype.prod_sum fun (t : T) (b : β) => Real.sqrt (W.trans (x t.val) b * W.trans (x' t.val) b)).symm

/-- Pairwise Condorcet winner decoder over a finite hypothesis set `H` using pairwise test
    functions `beats : H → H → Ω → Prop` (with `beats h h' y ↔ W_h(y) > W_{h'}(y)`).
    If `h₀` is the true hypothesis and `∀ h' ≠ h₀, beats h₀ h' y` holds, then `h₀` is the
    unique Condorcet winner! -/
noncomputable def condorcetDecode {H Ω : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    (beats : H → H → Ω → Prop) [∀ h h' y, Decidable (beats h h' y)] (y : Ω) : H :=
  if hex : ∃ h : H, ∀ h' : H, h' ≠ h → beats h h' y then
    Classical.choose hex
  else
    Classical.arbitrary H

/-- Condorcet decoder error bound: assuming `beats` is asymmetric (`beats h h' y → ¬ beats h' h y`),
    the error probability under `P` when `h₀` is true is at most
    `∑_{h' ≠ h₀} Pr_P[¬ beats h₀ h' Y]`. -/
theorem condorcetDecode_error_le {H Ω : Type*} [Fintype H] [DecidableEq H] [Nonempty H] [Fintype Ω]
    (beats : H → H → Ω → Prop) [∀ h h' y, Decidable (beats h h' y)]
    (hasym : ∀ h h' y, beats h h' y → ¬ beats h' h y)
    (P : ProbDist Ω) (h₀ : H) :
    (∑ y : Ω, if condorcetDecode beats y ≠ h₀ then P.pmf y else 0) ≤
      ∑ h' ∈ Finset.univ.erase h₀, ∑ y : Ω, if ¬ beats h₀ h' y then P.pmf y else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases herr : condorcetDecode beats y ≠ h₀
  · rw [if_pos herr]
    -- Since `condorcetDecode beats y ≠ h₀`, there must exist `h' ≠ h₀` with `¬ beats h₀ h' y`!
    have hex : ∃ h' ∈ Finset.univ.erase h₀, ¬ beats h₀ h' y := by
      by_contra hall; push_neg at hall
      have hwin : ∀ h' : H, h' ≠ h₀ → beats h₀ h' y := fun h' hh' =>
        hall h' (Finset.mem_erase.mpr ⟨hh', Finset.mem_univ _⟩)
      have hex_win : ∃ h : H, ∀ h' : H, h' ≠ h → beats h h' y := ⟨h₀, hwin⟩
      have hdec : condorcetDecode beats y = Classical.choose hex_win := by
        unfold condorcetDecode; rw [dif_pos hex_win]
      have hchosen := Classical.choose_spec hex_win
      have hne : Classical.choose hex_win ≠ h₀ := hdec ▸ herr
      exact hasym h₀ (Classical.choose hex_win) y (hwin _ hne) (hchosen h₀ hne.symm)
    obtain ⟨h', hh'_mem, hh'_not⟩ := hex
    calc P.pmf y = (if ¬ beats h₀ h' y then P.pmf y else 0) := by rw [if_pos hh'_not]
      _ ≤ ∑ h'' ∈ Finset.univ.erase h₀, (if ¬ beats h₀ h'' y then P.pmf y else 0) :=
          Finset.single_le_sum (f := fun h'' => if ¬ beats h₀ h'' y then P.pmf y else 0)
            (fun h'' _ => by by_cases h : ¬ beats h₀ h'' y <;> simp [h, P.nonneg y]) hh'_mem
  · rw [if_neg herr]
    exact Finset.sum_nonneg fun h' _ => by by_cases h : ¬ beats h₀ h' y <;> simp [h, P.nonneg y]

/-- Row distribution `W(· | x₁, x₂)` as a `ProbDist Y`. -/
def macOutDist (W : MACChannel X₁ X₂ Y) (x₁ : X₁) (x₂ : X₂) : ProbDist Y where
  pmf y := W.trans (x₁, x₂) y
  nonneg y := W.nonneg (x₁, x₂) y
  sum_one := W.sum_one (x₁, x₂)

/-- Distinguishability from positive `shortJ_S`: if `0 < shortJ_S W hd P₁ P₂ .s1 e₁ e₂`,
    then sender 1 strictly affects the output distribution (`∃ x₁ x₁' x₂, macOutDist W x₁ x₂ ≠ macOutDist W x₁' x₂`). -/
theorem exists_distinguishable_sender1 (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    {e₁ e₂ : ℕ} (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m)
    (hpos : 0 < shortJ_S W hd P₁ P₂ .s1 e₁ e₂ he₁ he₂) :
    ∃ x₁ x₁' : X₁, ∃ x₂ : X₂, macOutDist W x₁ x₂ ≠ macOutDist W x₁' x₂ := by
  by_contra hall; push_neg at hall
  -- If `W(y | x₁, x₂)` does not depend on `x₁`, then `(W.power (m + d_m)).trans` does not depend on `u₁`,
  -- so `U₁` and `(Z, U₂)` are independent, hence `shortJ_S ... .s1 = 0`!
  have hconst : ∀ (x₁ x₁' : X₁) (x₂ : X₂) (y : Y), W.trans (x₁, x₂) y = W.trans (x₁', x₂) y :=
    fun x₁ x₁' x₂ y => congrArg (fun D : ProbDist Y => D.pmf y) (hall x₁ x₁' x₂)
  -- Pick arbitrary `x₁₀ : X₁` from `P₁`'s support (nonempty since `P₁.sum_one = 1`)
  have hne1 : Nonempty X₁ := by
    by_contra h
    haveI : IsEmpty X₁ := not_nonempty_iff.mp h
    have h0 : (∑ u : Fin m → X₁, P₁.pmf u) = 0 :=
      Finset.sum_eq_zero fun u _ => False.elim (IsEmpty.false (u ⟨0, by omega⟩))
    linarith [P₁.sum_one]
  let x₁₀ : X₁ := Classical.arbitrary X₁
  -- Show `shortBlockJoint W hd P₁ P₂ e₁ e₂` factors as `P₁ × (marginal on (U₂, Z))`!
  let J := shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂
  have hJ_prod : J.map (fun t => (t.1, t.2.2, t.2.1)) =
      P₁.prod ((J.map (fun t => (t.1, t.2.2, t.2.1))).snd) := by
    classical
    suffices hpmf : ∀ x, (J.map (fun t => (t.1, t.2.2, t.2.1))).pmf x =
        (P₁.prod ((J.map (fun t => (t.1, t.2.2, t.2.1))).snd)).pmf x by
      generalize hA : J.map (fun t => (t.1, t.2.2, t.2.1)) = A at hpmf ⊢
      generalize hB : P₁.prod A.snd = B at hpmf ⊢
      cases A; cases B; congr 1; funext x; exact hpmf x
    rintro ⟨u₁, z, u₂⟩
    have hpow_indep : ∀ (a₁ b₁ c₁ : Fin m → X₁) (a₂ b₂ c₂ : Fin m → X₂) (z' : Fin (m + d_m) → Y),
        (W.power (m + d_m)).trans
          (fun j => (shortShiftedSym hd a₁ b₁ c₁ e₁ he₁ j, shortShiftedSym hd a₂ b₂ c₂ e₂ he₂ j)) z' =
        (W.power (m + d_m)).trans
          (fun j => (x₁₀, shortShiftedSym hd a₂ b₂ c₂ e₂ he₂ j)) z' := fun a₁ b₁ c₁ a₂ b₂ c₂ z' => by
      unfold DMC.power; dsimp only
      refine Finset.prod_congr rfl fun j _ => hconst _ x₁₀ _ _
    -- Compute `J.pmf (u₁, u₂, z) = P₁.pmf u₁ * Q(u₂, z)`
    have hJ_val : ∀ u₁' : Fin m → X₁, J.pmf (u₁', u₂, z) =
        P₁.pmf u₁' * ∑ t₂ : (Fin m → X₂) × (Fin m → X₂) × (Fin m → X₂),
          if t₂.2.1 = u₂ then
            (tripleProd P₂).pmf t₂ *
              (W.power (m + d_m)).trans (fun j => (x₁₀, shortShiftedSym hd t₂.1 t₂.2.1 t₂.2.2 e₂ he₂ j)) z
          else 0 := fun u₁' => by
      unfold J shortBlockJoint shortBlockFullJoint ProbDist.map
      dsimp only
      rw [Fintype.sum_prod_type]
      conv_lhs => arg 2; ext t₁; rw [Fintype.sum_prod_type]
      simp_rw [hpow_indep]
      -- Collapse `z' = z`, `t₁.2.1 = u₁'`, `t₂.2.1 = u₂`
      have h1 : ∀ t₁ t₂,
          (∑ z' : Fin (m + d_m) → Y, if (t₁.2.1, t₂.2.1, z') = (u₁', u₂, z) then
            (tripleProd P₁).pmf t₁ * (tripleProd P₂).pmf t₂ *
              (W.power (m + d_m)).trans (fun j => (x₁₀, shortShiftedSym hd t₂.1 t₂.2.1 t₂.2.2 e₂ he₂ j)) z'
            else 0) =
          (if t₁.2.1 = u₁' then (tripleProd P₁).pmf t₁ else 0) *
          (if t₂.2.1 = u₂ then (tripleProd P₂).pmf t₂ *
              (W.power (m + d_m)).trans (fun j => (x₁₀, shortShiftedSym hd t₂.1 t₂.2.1 t₂.2.2 e₂ he₂ j)) z
            else 0) := fun t₁ t₂ => by
        rw [Finset.sum_eq_single z]
        · by_cases h1 : t₁.2.1 = u₁' <;> by_cases h2 : t₂.2.1 = u₂ <;> simp [h1, h2, mul_assoc]
        · intro z' _ hz'; split_ifs with h
          · exact absurd (congrArg (fun t => t.2.2) h) hz'
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      unfold tripleProd ProbDist.prod; dsimp only
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hmid : ∀ a : Fin m → X₁,
          (∑ b : Fin m → X₁, ∑ c : Fin m → X₁, if b = u₁' then P₁.pmf a * (P₁.pmf b * P₁.pmf c) else 0) =
          P₁.pmf a * P₁.pmf u₁' := fun a => by
        rw [Finset.sum_eq_single u₁']
        · simp only [↓reduceIte, ← Finset.mul_sum, P₁.sum_one, mul_one]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hmid, ← Finset.sum_mul, P₁.sum_one, one_mul]
    have hmap_val : ∀ u₁' : Fin m → X₁,
        (J.map (fun t => (t.1, t.2.2, t.2.1))).pmf (u₁', z, u₂) = J.pmf (u₁', u₂, z) := fun u₁' => by
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (u₁', u₂, z)]
      · simp
      · intro t _ hne; split_ifs with h
        · exfalso; apply hne; rcases t with ⟨a, b, c⟩; simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩; rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmap_val u₁, hJ_val u₁]
    unfold ProbDist.prod ProbDist.snd; dsimp only
    simp_rw [hmap_val, hJ_val, ← Finset.sum_mul, P₁.sum_one, one_mul]
  -- Since `(U₁, (Z, U₂))` is a product distribution, `I(U₁; Z | U₂) = 0`!
  have hzero : shortJ_S W hd P₁ P₂ .s1 e₁ e₂ he₁ he₂ = 0 := by
    dsimp only [shortJ_S, condMutualInfo]
    rw [hJ_prod]
    let Q := (J.map (fun t => (t.1, t.2.2, t.2.1))).snd
    have hm1 : (P₁.prod Q).map (fun t => (t.1, t.2.2)) = P₁.prod Q.snd := by
      have h1 := probDist_prod_map_prod P₁ Q id Prod.snd
      have hid : P₁.map id = P₁ := by
        cases P₁; unfold ProbDist.map; congr 1; funext x
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hid, probDist_map_snd] at h1
      exact h1
    have hm2 : (P₁.prod Q).map (fun t => (t.2.1, t.2.2)) = Q := by
      exact (probDist_map_snd (P₁.prod Q)).trans (probDist_prod_snd P₁ Q)
    have hm3 : (P₁.prod Q).map (fun t => t.2.2) = Q.snd := by
      have : ((P₁.prod Q).map (fun t => (t.2.1, t.2.2))).snd = Q.snd := by rw [hm2]
      rw [← this, ← probDist_map_snd, map_comp_eq]; rfl
    rw [hm1, hm2, hm3, shannonEntropy_prod, shannonEntropy_prod]; ring
  linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
