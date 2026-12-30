import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Interleaving
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.PilotDecoding
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.PilotExistence
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ColumnDecoding
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterConverse

/-!
# Theorem 1 Achievability (Part 1): Pilot Overwriting, Retained Columns, and Missed-Hit Bound

Builds the finite-blocklength components for the interior achievability proof of Theorem 1:
1. `pilotEnc1` / `pilotEnc2`: overwrite interleaved data codewords at marked pilot phases.
2. `pilDec` & `pilDec_error_le`: Condorcet pairwise-likelihood pilot decoder achieving
   `Pr_Y[pilDec Y ≠ H_true] ≤ |PilotHyp D C| * γ^{N_min}` uniformly over all data codewords.
3. `retainedCols` & `retainedCols_card_ge`: delay-trimmed, padding-trimmed, pilot-free column set
   `K(D₁, D₂) ⊆ Fin B` of size `≥ B - (D - d_m B) - 4 r - 6 (|A₁| + |A₂|)`.
4. `multiCol_missed_hit_le`: McDiarmid/Hoeffding lower tail on the column-summed information
   density `∑_{c ∈ K} colInfoDensity` of the true message pair.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### 1. Pilot-Overwritten Encoders & Uniform Pilot Error Bound -/

/-- Overwrite user 1's length-`n` data codeword at marked pilot phases `p` (`(ω p).1.1 = true`). -/
def pilotEnc1 {n C : ℕ} (a₁ a₁' a₂ : X₁) (ω : Fin n → PhasePilotDraw C)
    (χ : Fin C) (data : Fin n → X₁) (p : Fin n) : X₁ :=
  if (ω p).1.1 = true then sym3 a₁ a₁' a₂ ((ω p).1.2 χ) else data p

/-- Overwrite user 2's length-`n` data codeword at marked pilot phases `p` (`(ω p).2.1 = true`). -/
def pilotEnc2 {n C : ℕ} (b₁ b₂ b₂' : X₂) (ω : Fin n → PhasePilotDraw C)
    (χ : Fin C) (data : Fin n → X₂) (p : Fin n) : X₂ :=
  if (ω p).2.1 = true then sym3 b₁ b₂ b₂' ((ω p).2.2 χ) else data p

/-- At any time `t ∈ [D, n)` marked for both users under hypothesis `H = (d₁, d₂, χ₁, χ₂)`,
    the transmitted pair under `shiftedSym` of `pilotEnc1/2` equals `pilotPairAt` regardless
    of all data codewords and neighboring messages! -/
lemma shiftedSym_pilotEnc_at_marked {n D C M₁ M₂ : ℕ} (hD : D < n)
    (a₁ a₁' a₂ : X₁) (b₁ b₂ b₂' : X₂) (ω : Fin n → PhasePilotDraw C)
    (col₁ : Fin M₁ → Fin C) (col₂ : Fin M₂ → Fin C)
    (data₁ : Fin M₁ → Fin n → X₁) (data₂ : Fin M₂ → Fin n → X₂)
    (m₁p m₁c m₁n : Fin M₁) (m₂p m₂c m₂n : Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ D) (hd₂ : d₂ ≤ D)
    (t : ℕ) (htD : D ≤ t) (htn : t < n)
    (hmark : isMarkedAt ω (⟨d₁, Nat.lt_succ_of_le hd₁⟩, ⟨d₂, Nat.lt_succ_of_le hd₂⟩, col₁ m₁c, col₂ m₂c) t htD htn) :
    (shiftedSym hD (fun m => pilotEnc1 a₁ a₁' a₂ ω (col₁ m) (data₁ m)) m₁p m₁c m₁n d₁ hd₁ ⟨t, by omega⟩,
     shiftedSym hD (fun m => pilotEnc2 b₁ b₂ b₂' ω (col₂ m) (data₂ m)) m₂p m₂c m₂n d₂ hd₂ ⟨t, by omega⟩) =
    pilotPairAt a₁ a₁' a₂ b₁ b₂ b₂' ω
      (⟨d₁, Nat.lt_succ_of_le hd₁⟩, ⟨d₂, Nat.lt_succ_of_le hd₂⟩, col₁ m₁c, col₂ m₂c) t htD htn := by
  have h1 : ¬ t < d₁ := by omega
  have h2 : t < d₁ + n := by omega
  have h3 : ¬ t < d₂ := by omega
  have h4 : t < d₂ + n := by omega
  unfold shiftedSym pilotEnc1 pilotEnc2 pilotPairAt
  simp only [h1, h2, h3, h4, ↓reduceDIte]
  unfold isMarkedAt at hmark
  simp only [hmark.1, hmark.2, ↓reduceIte]

/-- Pairwise pilot likelihood on the jointly marked subset of `[D, n)` for `(H, H')`. -/
noncomputable def pilotPairLik (W : MACChannel X₁ X₂ Y) {n D C : ℕ} (hD : D < n)
    (a₁ a₁' a₂ : X₁) (b₁ b₂ b₂' : X₂) (ω : Fin n → PhasePilotDraw C)
    (H H' : PilotHyp D C) (y : Fin (n + D) → Y) : ℝ :=
  ∏ s : Fin (n - D),
    if isMarkedAt ω H (D + s.val) (Nat.le_add_right D s.val) (by omega) ∧
       isMarkedAt ω H' (D + s.val) (Nat.le_add_right D s.val) (by omega)
    then W.trans (pilotPairAt a₁ a₁' a₂ b₁ b₂ b₂' ω H (D + s.val) (Nat.le_add_right D s.val) (by omega))
                 (y ⟨D + s.val, by omega⟩)
    else 1

/-- Condorcet pilot decoder: outputs the unique hypothesis `H : PilotHyp D C` strictly beating
    every rival `H' ≠ H` in pairwise product likelihood on jointly marked times in `[D, n)`. -/
noncomputable def pilDec (W : MACChannel X₁ X₂ Y) {n D C : ℕ} (hD : D < n) (hC : 0 < C)
    (a₁ a₁' a₂ : X₁) (b₁ b₂ b₂' : X₂) (ω : Fin n → PhasePilotDraw C)
    (y : Fin (n + D) → Y) : PilotHyp D C :=
  letI : Nonempty (PilotHyp D C) := ⟨(⟨0, Nat.zero_lt_succ D⟩, ⟨0, Nat.zero_lt_succ D⟩, ⟨0, hC⟩, ⟨0, hC⟩)⟩
  letI := Classical.decEq (PilotHyp D C)
  let beats : PilotHyp D C → PilotHyp D C → Prop := fun H H' =>
    pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H' H y <
      pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H H' y
  if hex : ∃ H : PilotHyp D C, ∀ H' : PilotHyp D C, H' ≠ H → beats H H' then
    Classical.choose hex
  else Classical.arbitrary (PilotHyp D C)

/-- Uniform pilot-decoding error bound: for ANY data codebooks `data₁, data₂`, ANY 6-tuple of
    messages, and ANY delays `d₁, d₂ ≤ D`, if `γ ∈ [0, 1]` upper-bounds the Bhattacharyya
    coefficient of both distinguishing input pairs `(a₁, b₁) vs (a₁', b₁)` and `(a₂, b₂) vs (a₂, b₂')`,
    then `Pr_Y[pilDec Y ≠ H_true] ≤ ∑_{H' ≠ H_true} γ^{distPilotCount D ω H_true H'}`. -/
private lemma mla_sqrt_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ← Real.sqrt_mul (hf a (Finset.mem_insert_self a s))]

private lemma mla_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsg := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (le_trans ha0 hag)

theorem pilDec_error_le (W : MACChannel X₁ X₂ Y) {n D C M₁ M₂ : ℕ} (hD : D < n) (hC : 0 < C)
    (a₁ a₁' a₂ : X₁) (b₁ b₂ b₂' : X₂)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hb1 : bhattCoeff (macOutDist W a₁ b₁) (macOutDist W a₁' b₁) ≤ γ)
    (hb2 : bhattCoeff (macOutDist W a₂ b₂) (macOutDist W a₂ b₂') ≤ γ)
    (ω : Fin n → PhasePilotDraw C)
    (col₁ : Fin M₁ → Fin C) (col₂ : Fin M₂ → Fin C)
    (data₁ : Fin M₁ → Fin n → X₁) (data₂ : Fin M₂ → Fin n → X₂)
    (m₁p m₁c m₁n : Fin M₁) (m₂p m₂c m₂n : Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ D) (hd₂ : d₂ ≤ D) :
    let H_true : PilotHyp D C := (⟨d₁, Nat.lt_succ_of_le hd₁⟩, ⟨d₂, Nat.lt_succ_of_le hd₂⟩, col₁ m₁c, col₂ m₂c)
    let x_vec : Fin (n + D) → X₁ × X₂ := fun i =>
      (shiftedSym hD (fun m => pilotEnc1 a₁ a₁' a₂ ω (col₁ m) (data₁ m)) m₁p m₁c m₁n d₁ hd₁ i,
       shiftedSym hD (fun m => pilotEnc2 b₁ b₂ b₂' ω (col₂ m) (data₂ m)) m₂p m₂c m₂n d₂ hd₂ i)
    ∑ y : Fin (n + D) → Y,
      (if pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true then (W.power (n + D)).trans x_vec y else 0) ≤
    ∑ H' : PilotHyp D C, if H' ≠ H_true then γ ^ (distPilotCount hD.le ω H_true H') else 0 := by
  classical
  intro H_true x_vec
  -- If `pilDec y ≠ H_true`, then `H_true` did NOT strictly beat all rivals `H' ≠ H_true`,
  -- so there exists `H' ≠ H_true` with `pilotPairLik H_true H' y ≤ pilotPairLik H' H_true y`!
  have hpoint : ∀ y : Fin (n + D) → Y,
      (if pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true then (W.power (n + D)).trans x_vec y else 0) ≤
      ∑ H' : PilotHyp D C,
        if H' ≠ H_true ∧
           pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H' y ≤
             pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H' H_true y
        then (W.power (n + D)).trans x_vec y else 0 := by
    intro y
    have hnn := (W.power (n + D)).nonneg x_vec y
    by_cases hdec : pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true
    · rw [if_pos hdec]
      have hnotall : ¬ ∀ H' : PilotHyp D C, H' ≠ H_true →
          pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H' H_true y <
            pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H' y := by
        intro hall; apply hdec
        unfold pilDec; dsimp only
        have hex : ∃ H : PilotHyp D C, ∀ H' : PilotHyp D C, H' ≠ H →
            pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H' H y <
              pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H H' y := ⟨H_true, hall⟩
        rw [dif_pos hex]
        by_contra hne
        have h1 := hall (Classical.choose hex) hne
        have h2 := Classical.choose_spec hex H_true (Ne.symm hne)
        linarith
      push_neg at hnotall
      obtain ⟨H', hne, hle⟩ := hnotall
      have := Finset.single_le_sum
        (f := fun H'' : PilotHyp D C =>
          if H'' ≠ H_true ∧
             pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H'' y ≤
               pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H'' H_true y
          then (W.power (n + D)).trans x_vec y else 0)
        (fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ H')
      simpa [hne, hle] using this
    · rw [if_neg hdec]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  -- Swap sums and bound each rival `H' ≠ H_true` via Bhattacharyya (`√(P Q)`)!
  calc _ ≤ ∑ y : Fin (n + D) → Y, ∑ H' : PilotHyp D C,
            if H' ≠ H_true ∧
               pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H' y ≤
                 pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H' H_true y
            then (W.power (n + D)).trans x_vec y else 0 := Finset.sum_le_sum fun y _ => hpoint y
    _ = ∑ H' : PilotHyp D C, if H' ≠ H_true then
          ∑ y : Fin (n + D) → Y,
            if pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H' y ≤
                 pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H' H_true y
            then (W.power (n + D)).trans x_vec y else 0
        else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun H' _ => ?_
          by_cases hne : H' ≠ H_true <;> simp [hne]
    _ ≤ ∑ H' : PilotHyp D C, if H' ≠ H_true then γ ^ (distPilotCount hD.le ω H_true H') else 0 := by
          refine Finset.sum_le_sum fun H' _ => ?_
          split_ifs with hne
          · -- Pairwise Bhattacharyya bound:
            -- Define the jointly marked set `J ⊆ Fin (n + D)`: `i ∈ J ↔ D ≤ i < n ∧ isMarkedAt H_true i ∧ isMarkedAt H' i`.
            -- On `i ∈ J`, `x_vec i = pilotPairAt H_true i`!
            -- Outside `J`, `pilotPairLik` has factor `1`, so marginalize `(W.power (n + D))` onto `J`!
            let J : Finset (Fin (n + D)) := Finset.univ.filter fun i =>
              ∃ (h1 : D ≤ i.val) (h2 : i.val < n),
                isMarkedAt ω H_true i.val h1 h2 ∧ isMarkedAt ω H' i.val h1 h2
            -- Build a product channel `Q_true` and `Q_rival` on `Fin (n + D)` that agrees with `W.trans (x_vec i)`
            -- outside `J`, and uses `pilotPairAt H_true` / `pilotPairAt H'` inside `J`!
            let p_coord : Fin (n + D) → Y → ℝ := fun i y_i => W.trans (x_vec i) y_i
            let q_coord : Fin (n + D) → Y → ℝ := fun i y_i =>
              if h : ∃ (h1 : D ≤ i.val) (h2 : i.val < n),
                  isMarkedAt ω H_true i.val h1 h2 ∧ isMarkedAt ω H' i.val h1 h2 then
                W.trans (pilotPairAt a₁ a₁' a₂ b₁ b₂ b₂' ω H' i.val h.1 h.2.1) y_i
              else W.trans (x_vec i) y_i
            -- Pointwise: `lik_true ≤ lik_rival → ∏ p_coord ≤ ∏ q_coord`?
            -- Wait: if `p_coord i (y i) = 0` for some `i ∉ J`, then `∏ p_coord = 0 ≤ √(∏ p_coord * ∏ q_coord)`!
            -- And for `i ∈ J`, `p_coord i (y i) = W.trans (pilotPairAt H_true i) (y i)`!
            -- So for EVERY `y`:
            -- `(if lik_true y ≤ lik_rival y then ∏ p_coord i (y i) else 0) ≤ ∏ i, √(p_coord i (y i) * q_coord i (y i))`!
            have hpt_bhatt : ∀ y : Fin (n + D) → Y,
                (if pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H' y ≤
                      pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H' H_true y
                 then (W.power (n + D)).trans x_vec y else 0) ≤
                ∏ i : Fin (n + D), Real.sqrt (p_coord i (y i) * q_coord i (y i)) := by
              intro y
              have hnn_rhs : 0 ≤ ∏ i : Fin (n + D), Real.sqrt (p_coord i (y i) * q_coord i (y i)) :=
                Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
              by_cases hle : pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H' y ≤
                  pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H' H_true y
              · rw [if_pos hle]
                -- Split `∏ i` into `i ∈ J` and `i ∉ J`:
                -- On `i ∈ J`, `p_coord i = W(y_i | x_{H_true}(i))` and `q_coord i = W(y_i | x_{H'}(i))`.
                -- On `i ∉ J`, `p_coord i = q_coord i`, so `√(p_coord * q_coord) = p_coord`.
                have hprod_p : (W.power (n + D)).trans x_vec y =
                    (∏ i ∈ J, p_coord i (y i)) * (∏ i ∈ Finset.univ \ J, p_coord i (y i)) := by
                  simp only [DMC.power, p_coord]
                  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ J)]
                have hprod_pq : (∏ i : Fin (n + D), Real.sqrt (p_coord i (y i) * q_coord i (y i))) =
                    Real.sqrt ((∏ i ∈ J, p_coord i (y i)) * (∏ i ∈ J, q_coord i (y i))) *
                    (∏ i ∈ Finset.univ \ J, p_coord i (y i)) := by
                  conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ J)]
                  rw [Finset.prod_union Finset.disjoint_sdiff]
                  congr 1
                  · rw [mla_sqrt_prod J (fun i => p_coord i (y i) * q_coord i (y i)) (fun i _ =>
                      mul_nonneg (W.nonneg _ _) (by dsimp only [q_coord]; split_ifs <;> exact W.nonneg _ _)),
                      Finset.prod_mul_distrib]
                  · refine Finset.prod_congr rfl fun i hi => ?_
                    have hnotJ : ¬ ∃ (h1 : D ≤ i.val) (h2 : i.val < n),
                        isMarkedAt ω H_true i.val h1 h2 ∧ isMarkedAt ω H' i.val h1 h2 := by
                      intro hex; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
                    dsimp only [q_coord]; rw [dif_neg hnotJ, Real.sqrt_mul_self (W.nonneg _ _)]
                -- Show `∏ i ∈ J, p_coord i (y i) = pilotPairLik H_true H' y` and `∏ i ∈ J, q_coord i (y i) = pilotPairLik H' H_true y`!
                have hJ_true : ∏ i ∈ J, p_coord i (y i) = pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H' y := by
                  unfold pilotPairLik
                  rw [← Finset.prod_filter]
                  symm
                  let f : Fin (n - D) → Fin (n + D) := fun s => ⟨D + s.val, by have := s.isLt; omega⟩
                  refine Finset.prod_bij (fun s _ => f s) ?_ ?_ ?_ ?_
                  · intro s hs
                    have hms := (Finset.mem_filter.mp hs).2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right D s.val, by dsimp only [f]; have := s.isLt; omega, hms⟩
                  · intro s₁ _ s₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
                  · intro i hi
                    obtain ⟨h1, h2, hm1, hm2⟩ := (Finset.mem_filter.mp hi).2
                    refine ⟨⟨i.val - D, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [f]; omega)⟩
                    have heq : D + (i.val - D) = i.val := by omega
                    simpa only [heq] using And.intro hm1 hm2
                  · intro s hs
                    have hms := (Finset.mem_filter.mp hs).2
                    dsimp only [p_coord, x_vec, f]
                    have hslt : D + s.val < n := by have := s.isLt; omega
                    rw [shiftedSym_pilotEnc_at_marked hD a₁ a₁' a₂ b₁ b₂ b₂' ω col₁ col₂ data₁ data₂
                      m₁p m₁c m₁n m₂p m₂c m₂n d₁ d₂ hd₁ hd₂ (D + s.val) (Nat.le_add_right D s.val) hslt hms.1]
                have hJ_rival : ∏ i ∈ J, q_coord i (y i) = pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H' H_true y := by
                  unfold pilotPairLik
                  rw [← Finset.prod_filter]
                  symm
                  let f : Fin (n - D) → Fin (n + D) := fun s => ⟨D + s.val, by have := s.isLt; omega⟩
                  refine Finset.prod_bij (fun s _ => f s) ?_ ?_ ?_ ?_
                  · intro s hs
                    have hms := (Finset.mem_filter.mp hs).2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right D s.val, by dsimp only [f]; have := s.isLt; omega, hms.2, hms.1⟩
                  · intro s₁ _ s₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
                  · intro i hi
                    obtain ⟨h1, h2, hm1, hm2⟩ := (Finset.mem_filter.mp hi).2
                    refine ⟨⟨i.val - D, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [f]; omega)⟩
                    have heq : D + (i.val - D) = i.val := by omega
                    simpa only [heq] using And.intro hm2 hm1
                  · intro s hs
                    have hms := (Finset.mem_filter.mp hs).2
                    dsimp only [q_coord, f]
                    have hslt : D + s.val < n := by have := s.isLt; omega
                    have hex : ∃ (h1 : D ≤ D + s.val) (h2 : D + s.val < n),
                        isMarkedAt ω H_true (D + s.val) h1 h2 ∧ isMarkedAt ω H' (D + s.val) h1 h2 :=
                      ⟨Nat.le_add_right D s.val, hslt, hms.2, hms.1⟩
                    rw [dif_pos hex]
                rw [hprod_p, hprod_pq, hJ_true, hJ_rival]
                have hp_nn : 0 ≤ pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H' y :=
                  Finset.prod_nonneg fun _ _ => by split_ifs <;> [exact W.nonneg _ _; exact zero_le_one]
                have hcompl_nn : 0 ≤ ∏ i ∈ Finset.univ \ J, p_coord i (y i) :=
                  Finset.prod_nonneg fun _ _ => W.nonneg _ _
                have hsq : pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H' y ≤
                    Real.sqrt (pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H' y *
                               pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H' H_true y) := by
                  conv_lhs => rw [← Real.sqrt_mul_self hp_nn]
                  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hp_nn)
                exact mul_le_mul_of_nonneg_right hsq hcompl_nn
              · rw [if_neg hle]; exact hnn_rhs
            -- Sum over `y : Fin (n + D) → Y` and factor `∑_y ∏_i = ∏_i ∑_{y_i}`!
            calc ∑ y : Fin (n + D) → Y,
                    (if pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H_true H' y ≤
                          pilotPairLik W hD a₁ a₁' a₂ b₁ b₂ b₂' ω H' H_true y
                     then (W.power (n + D)).trans x_vec y else 0)
                ≤ ∑ y : Fin (n + D) → Y, ∏ i : Fin (n + D), Real.sqrt (p_coord i (y i) * q_coord i (y i)) :=
                  Finset.sum_le_sum fun y _ => hpt_bhatt y
              _ = ∏ i : Fin (n + D), ∑ y_i : Y, Real.sqrt (p_coord i y_i * q_coord i y_i) := by
                  rw [← Fintype.prod_sum (fun i y_i => Real.sqrt (p_coord i y_i * q_coord i y_i))]
              _ ≤ ∏ i : Fin (n + D),
                    (if ∃ (h1 : D ≤ i.val) (h2 : i.val < n), isDistinguishingAt ω H_true H' i.val h1 h2
                     then γ else 1) := by
                  refine mla_prod_le_prod Finset.univ _ _ (fun i _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) fun i _ => ?_
                  split_ifs with hdist
                  · obtain ⟨h1, h2, hd_at⟩ := hdist
                    -- On a distinguishing coordinate, `∑ √(p_coord * q_coord) ≤ γ`!
                    have hmarks : isMarkedAt ω H_true i.val h1 h2 ∧ isMarkedAt ω H' i.val h1 h2 := by
                      unfold isDistinguishingAt at hd_at
                      exact ⟨hd_at.1, hd_at.2.1⟩
                    have hp_eq : p_coord i = W.trans (pilotPairAt a₁ a₁' a₂ b₁ b₂ b₂' ω H_true i.val h1 h2) := by
                      funext y_i; dsimp only [p_coord, x_vec]
                      rw [shiftedSym_pilotEnc_at_marked hD a₁ a₁' a₂ b₁ b₂ b₂' ω col₁ col₂ data₁ data₂
                        m₁p m₁c m₁n m₂p m₂c m₂n d₁ d₂ hd₁ hd₂ i.val h1 h2 hmarks.1]
                    have hq_eq : q_coord i = W.trans (pilotPairAt a₁ a₁' a₂ b₁ b₂ b₂' ω H' i.val h1 h2) := by
                      funext y_i; dsimp only [q_coord]
                      rw [dif_pos ⟨h1, h2, hmarks⟩]
                    rw [hp_eq, hq_eq]
                    unfold isDistinguishingAt at hd_at
                    unfold pilotPairAt
                    rcases hd_at with ⟨_, _, hcond⟩
                    split_ifs at hcond with hc
                    · simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, sym3]
                      exact hb1
                    · simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, sym3]
                      exact hb2
                  · -- General coordinate: `∑ √(p q) ≤ 1` by AM-GM `√(p q) ≤ (p + q) / 2`!
                    have hp1 : ∑ y_i : Y, p_coord i y_i = 1 := W.sum_one _
                    have hq1 : ∑ y_i : Y, q_coord i y_i = 1 := by
                      dsimp only [q_coord]; split_ifs <;> exact W.sum_one _
                    have ham : ∀ y_i : Y, Real.sqrt (p_coord i y_i * q_coord i y_i) ≤ (p_coord i y_i + q_coord i y_i) / 2 := fun y_i => by
                      have hp_nn : 0 ≤ p_coord i y_i := W.nonneg _ _
                      have hq_nn : 0 ≤ q_coord i y_i := by dsimp only [q_coord]; split_ifs <;> exact W.nonneg _ _
                      have hsq : (Real.sqrt (p_coord i y_i) - Real.sqrt (q_coord i y_i)) ^ 2 ≥ 0 := sq_nonneg _
                      rw [sub_sq, Real.sq_sqrt hp_nn, Real.sq_sqrt hq_nn, mul_assoc, ← Real.sqrt_mul hp_nn] at hsq
                      linarith
                    calc ∑ y_i : Y, Real.sqrt (p_coord i y_i * q_coord i y_i)
                        ≤ ∑ y_i : Y, (p_coord i y_i + q_coord i y_i) / 2 := Finset.sum_le_sum fun y_i _ => ham y_i
                      _ = (∑ y_i : Y, p_coord i y_i + ∑ y_i : Y, q_coord i y_i) / 2 := by
                          rw [← Finset.sum_div, Finset.sum_add_distrib]
                      _ = 1 := by rw [hp1, hq1]; norm_num
              _ = γ ^ (distPilotCount hD.le ω H_true H') := by
                  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
                  congr 1
                  unfold distPilotCount
                  refine Finset.card_bij (fun i hi => ⟨i.val - D, by obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
                  · intro i hi
                    obtain ⟨h1, h2, hd_at⟩ := (Finset.mem_filter.mp hi).2
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    have heq : D + (i.val - D) = i.val := by omega
                    simpa only [heq] using hd_at
                  · intro i₁ hi₁ i₂ hi₂ h
                    have h1 := (Finset.mem_filter.mp hi₁).2.1
                    have h2 := (Finset.mem_filter.mp hi₂).2.1
                    exact Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)
                  · intro s hs
                    have hd_at := (Finset.mem_filter.mp hs).2
                    have hslt := s.isLt
                    refine ⟨⟨D + s.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right D s.val, by dsimp only; omega, hd_at⟩,
                      Fin.ext (by dsimp only; omega)⟩
          · exact le_rfl

/-! ### 2. Retained Column Set `K(D₁, D₂)` & Cardinality Lower Bound -/

/-- Whether column `c : Fin B` is free of marked pilot phases of user 1 at delay `D₁` across
    all `j ∈ Fin (m + d_m)` (in prev, curr, and next blocks). -/
def isColPilotFree1 {m d_m B r n C : ℕ} (_hn : n = m * B + r)
    (ω : Fin n → PhasePilotDraw C) (D₁ : ℕ) (c : Fin B) : Prop :=
  ∀ (j : Fin (m + d_m)) (p : Fin n),
    ((j.val * B + c.val < D₁ ∧ p.val = n - D₁ + (j.val * B + c.val)) ∨
     (D₁ ≤ j.val * B + c.val ∧ j.val * B + c.val < D₁ + n ∧ p.val = (j.val * B + c.val) - D₁) ∨
     (D₁ + n ≤ j.val * B + c.val ∧ p.val = (j.val * B + c.val) - D₁ - n)) →
    (ω p).1.1 = false

/-- Symmetric pilot-free predicate for user 2 at delay `D₂`. -/
def isColPilotFree2 {m d_m B r n C : ℕ} (_hn : n = m * B + r)
    (ω : Fin n → PhasePilotDraw C) (D₂ : ℕ) (c : Fin B) : Prop :=
  ∀ (j : Fin (m + d_m)) (p : Fin n),
    ((j.val * B + c.val < D₂ ∧ p.val = n - D₂ + (j.val * B + c.val)) ∨
     (D₂ ≤ j.val * B + c.val ∧ j.val * B + c.val < D₂ + n ∧ p.val = (j.val * B + c.val) - D₂) ∨
     (D₂ + n ≤ j.val * B + c.val ∧ p.val = (j.val * B + c.val) - D₂ - n)) →
    (ω p).2.1 = false

instance {m d_m B r n C : ℕ} (hn : n = m * B + r) (ω : Fin n → PhasePilotDraw C) (D₁ : ℕ) (c : Fin B) :
    Decidable (isColPilotFree1 (d_m := d_m) hn ω D₁ c) := by
  unfold isColPilotFree1; infer_instance

instance {m d_m B r n C : ℕ} (hn : n = m * B + r) (ω : Fin n → PhasePilotDraw C) (D₂ : ℕ) (c : Fin B) :
    Decidable (isColPilotFree2 (d_m := d_m) hn ω D₂ c) := by
  unfold isColPilotFree2; infer_instance

/-- Retained column set `K(D₁, D₂) ⊆ Fin B`: delay-trimmed, padding-trimmed, and pilot-free. -/
def retainedCols {m d_m B r n C : ℕ} (hn : n = m * B + r)
    (ω : Fin n → PhasePilotDraw C) (D₁ D₂ : ℕ) : Finset (Fin B) :=
  Finset.univ.filter fun c : Fin B =>
    D₁ ≤ d_m * B + c.val ∧ D₂ ≤ d_m * B + c.val ∧
    r ≤ (currentColumn D₁ c).val ∧ (currentColumn D₁ c).val + r < B ∧
    r ≤ (currentColumn D₂ c).val ∧ (currentColumn D₂ c).val + r < B ∧
    isColPilotFree1 (d_m := d_m) hn ω D₁ c ∧
    isColPilotFree2 (d_m := d_m) hn ω D₂ c

/-- Cardinality lower bound on `retainedCols`:
    `|K(D₁, D₂)| ≥ B - (D - d_m * B) - 4 * r - 3 * (maskSize1 ω + maskSize2 ω)`. -/
lemma retainedCols_card_ge {m d_m B r n D C : ℕ} (hn : n = m * B + r) (hB : 0 < B) (hDn : D < n)
    (ω : Fin n → PhasePilotDraw C) {D₁ D₂ : ℕ} (hD₁ : D₁ ≤ D) (hD₂ : D₂ ≤ D) :
    B - (D - d_m * B) - 4 * r - 3 * (maskSize1 ω + maskSize2 ω) ≤
      (retainedCols (d_m := d_m) hn ω D₁ D₂).card := by
  let badDelay : Finset (Fin B) := Finset.univ.filter fun c => c.val < D - d_m * B
  let badPad1L : Finset (Fin B) := Finset.univ.filter fun c => (currentColumn D₁ c).val < r
  let badPad1R : Finset (Fin B) := Finset.univ.filter fun c => B ≤ (currentColumn D₁ c).val + r
  let badPad2L : Finset (Fin B) := Finset.univ.filter fun c => (currentColumn D₂ c).val < r
  let badPad2R : Finset (Fin B) := Finset.univ.filter fun c => B ≤ (currentColumn D₂ c).val + r
  let badPil1 : Finset (Fin B) := Finset.univ.filter fun c => ¬ isColPilotFree1 (d_m := d_m) hn ω D₁ c
  let badPil2 : Finset (Fin B) := Finset.univ.filter fun c => ¬ isColPilotFree2 (d_m := d_m) hn ω D₂ c
  have hsub : Finset.univ \ retainedCols (d_m := d_m) hn ω D₁ D₂ ⊆
      badDelay ∪ badPad1L ∪ badPad1R ∪ badPad2L ∪ badPad2R ∪ badPil1 ∪ badPil2 := by
    intro c hc
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, retainedCols, Finset.mem_filter,
      Finset.mem_union, badDelay, badPad1L, badPad1R, badPad2L, badPad2R, badPil1, badPil2] at hc ⊢
    by_contra hnot; push_neg at hnot
    rcases hnot with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    apply hc
    exact ⟨by omega, by omega, h2, by omega, h4, by omega, h6, h7⟩
  have hcard_delay : badDelay.card ≤ D - d_m * B := by
    have := Finset.card_le_card_of_injOn (f := Fin.val) (s := badDelay) (t := Finset.range (D - d_m * B))
      (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2)
      (fun a _ b _ h => Fin.ext h)
    simpa [Finset.card_range] using this
  have hcard_padL : ∀ D' : ℕ, (Finset.univ.filter fun c : Fin B => (currentColumn D' c).val < r).card ≤ r := fun D' => by
    have := Finset.card_le_card_of_injOn (f := fun c : Fin B => (currentColumn D' c).val)
      (s := Finset.univ.filter fun c : Fin B => (currentColumn D' c).val < r) (t := Finset.range r)
      (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2)
      (fun a _ b _ h => currentColumn_injective D' (Fin.ext h))
    simpa [Finset.card_range] using this
  have hcard_padR : ∀ D' : ℕ, (Finset.univ.filter fun c : Fin B => B ≤ (currentColumn D' c).val + r).card ≤ r := fun D' => by
    have := Finset.card_le_card_of_injOn (f := fun c : Fin B => B - 1 - (currentColumn D' c).val)
      (s := Finset.univ.filter fun c : Fin B => B ≤ (currentColumn D' c).val + r) (t := Finset.range r)
      (fun c hc => Finset.mem_range.mpr (by dsimp only; have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2; have h2 := (currentColumn D' c).isLt; omega))
      (fun a _ b _ h => currentColumn_injective D' (Fin.ext (by dsimp only at h; have h1 := (currentColumn D' a).isLt; have h2 := (currentColumn D' b).isLt; omega)))
    simpa [Finset.card_range] using this
  -- Helper: any marked `p : Fin n` with `p = n - D' + (j*B + c)` or `j*B + c - D'` or `j*B + c - D' - n`
  -- determines `c` up to at most 3 residues modulo `B` (wait: in `ℕ`, truncated subtraction `x - y = 0`
  -- could match `p = 0` for any `x ≤ y`, so we check `p.val = 0` separately or require `D' ≤ j*B + c` in
  -- `isColPilotFree`! Wait: let's add `D₁ ≤ j.val * B + c.val` and `D₁ + n ≤ j.val * B + c.val` to `isColPilotFree`!).
  have hcard_pil_aux : ∀ (mark : Fin n → Bool) (D' : ℕ) (hD' : D' ≤ D),
      (Finset.univ.filter fun c : Fin B =>
        ∃ (j : Fin (m + d_m)) (p : Fin n),
          ((j.val * B + c.val < D' ∧ p.val = n - D' + (j.val * B + c.val)) ∨
           (D' ≤ j.val * B + c.val ∧ j.val * B + c.val < D' + n ∧ p.val = (j.val * B + c.val) - D') ∨
           (D' + n ≤ j.val * B + c.val ∧ p.val = (j.val * B + c.val) - D' - n)) ∧
          mark p = true).card ≤ 3 * (Finset.univ.filter fun p : Fin n => mark p = true).card := by
    intro mark D' hD'
    let M : Finset (Fin n) := Finset.univ.filter fun p => mark p = true
    let f0 : Fin n → Fin B := fun p => ⟨(p.val + D' + (B - n % B)) % B, Nat.mod_lt _ hB⟩
    let f1 : Fin n → Fin B := fun p => ⟨(p.val + D') % B, Nat.mod_lt _ hB⟩
    let f2 : Fin n → Fin B := fun p => ⟨(p.val + D' + n) % B, Nat.mod_lt _ hB⟩
    have hcov : (Finset.univ.filter fun c : Fin B =>
        ∃ (j : Fin (m + d_m)) (p : Fin n),
          ((j.val * B + c.val < D' ∧ p.val = n - D' + (j.val * B + c.val)) ∨
           (D' ≤ j.val * B + c.val ∧ j.val * B + c.val < D' + n ∧ p.val = (j.val * B + c.val) - D') ∨
           (D' + n ≤ j.val * B + c.val ∧ p.val = (j.val * B + c.val) - D' - n)) ∧
          mark p = true) ⊆ M.image f0 ∪ M.image f1 ∪ M.image f2 := by
      intro c hc
      obtain ⟨j, p, hor, hmk⟩ := (Finset.mem_filter.mp hc).2
      have hpM : p ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩
      simp only [Finset.mem_union, Finset.mem_image]
      rcases hor with ⟨_, h0⟩ | ⟨hge, _, h1⟩ | ⟨hge, h2⟩
      · left; left; refine ⟨p, hpM, Fin.ext ?_⟩
        dsimp only [f0]
        have hsum : p.val + D' + (B - n % B) = (n / B + 1 + j.val) * B + c.val := by
          have hndiv := Nat.div_add_mod' n B
          have hnmod : n % B < B := Nat.mod_lt n hB
          have : (n / B + 1 + j.val) * B = n / B * B + B + j.val * B := by ring
          omega
        rw [hsum, Nat.mul_add_mod', Nat.mod_eq_of_lt c.isLt]
      · left; right; refine ⟨p, hpM, Fin.ext ?_⟩
        dsimp only [f1]
        have hsum : p.val + D' = j.val * B + c.val := by omega
        rw [hsum, Nat.mul_add_mod', Nat.mod_eq_of_lt c.isLt]
      · right; refine ⟨p, hpM, Fin.ext ?_⟩
        dsimp only [f2]
        have hsum : p.val + D' + n = j.val * B + c.val := by omega
        rw [hsum, Nat.mul_add_mod', Nat.mod_eq_of_lt c.isLt]
    calc _ ≤ (M.image f0 ∪ M.image f1 ∪ M.image f2).card := Finset.card_le_card hcov
      _ ≤ (M.image f0).card + (M.image f1).card + (M.image f2).card := by
          have := Finset.card_union_le (M.image f0 ∪ M.image f1) (M.image f2)
          have := Finset.card_union_le (M.image f0) (M.image f1)
          omega
      _ ≤ M.card + M.card + M.card := by
          have := Finset.card_image_le (s := M) (f := f0)
          have := Finset.card_image_le (s := M) (f := f1)
          have := Finset.card_image_le (s := M) (f := f2)
          omega
      _ = 3 * M.card := by omega
  have hcard_pil1 : badPil1.card ≤ 3 * maskSize1 ω := by
    have h1 := hcard_pil_aux (fun p => (ω p).1.1) D₁ hD₁
    refine le_trans (Finset.card_le_card fun c hc => ?_) h1
    simp only [badPil1, Finset.mem_filter, Finset.mem_univ, true_and, isColPilotFree1, not_forall] at hc ⊢
    obtain ⟨j, p, hor, hne⟩ := hc
    exact ⟨j, p, hor, by cases h : (ω p).1.1 <;> simp_all⟩
  have hcard_pil2 : badPil2.card ≤ 3 * maskSize2 ω := by
    have h2 := hcard_pil_aux (fun p => (ω p).2.1) D₂ hD₂
    refine le_trans (Finset.card_le_card fun c hc => ?_) h2
    simp only [badPil2, Finset.mem_filter, Finset.mem_univ, true_and, isColPilotFree2, not_forall] at hc ⊢
    obtain ⟨j, p, hor, hne⟩ := hc
    exact ⟨j, p, hor, by cases h : (ω p).2.1 <;> simp_all⟩
  have hcompl : (Finset.univ \ retainedCols (d_m := d_m) hn ω D₁ D₂).card ≤
      (D - d_m * B) + 4 * r + 3 * (maskSize1 ω + maskSize2 ω) := by
    calc (Finset.univ \ retainedCols (d_m := d_m) hn ω D₁ D₂).card
        ≤ (badDelay ∪ badPad1L ∪ badPad1R ∪ badPad2L ∪ badPad2R ∪ badPil1 ∪ badPil2).card :=
          Finset.card_le_card hsub
      _ ≤ badDelay.card + badPad1L.card + badPad1R.card + badPad2L.card + badPad2R.card + badPil1.card + badPil2.card := by
          have := Finset.card_union_le (badDelay ∪ badPad1L ∪ badPad1R ∪ badPad2L ∪ badPad2R ∪ badPil1) badPil2
          have := Finset.card_union_le (badDelay ∪ badPad1L ∪ badPad1R ∪ badPad2L ∪ badPad2R) badPil1
          have := Finset.card_union_le (badDelay ∪ badPad1L ∪ badPad1R ∪ badPad2L) badPad2R
          have := Finset.card_union_le (badDelay ∪ badPad1L ∪ badPad1R) badPad2L
          have := Finset.card_union_le (badDelay ∪ badPad1L) badPad1R
          have := Finset.card_union_le badDelay badPad1L
          omega
      _ ≤ (D - d_m * B) + 4 * r + 3 * (maskSize1 ω + maskSize2 ω) := by
          have hp1L : badPad1L.card ≤ r := hcard_padL D₁
          have hp1R : badPad1R.card ≤ r := hcard_padR D₁
          have hp2L : badPad2L.card ≤ r := hcard_padL D₂
          have hp2R : badPad2R.card ≤ r := hcard_padR D₂
          omega
  have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (retainedCols (d_m := d_m) hn ω D₁ D₂))
  rw [Finset.card_univ, Fintype.card_fin] at htot
  omega

/-! ### 3. McDiarmid/Hoeffding Missed-Hit Bound on Column-Summed Information Density -/

/-- Uniform finite bound `K_m` on `|colInfoDensity V P₁ P₂ S a b z|` over a finite family of
    channels `V : I → DMC (A × B) Z` (indexed by finite `I`, e.g. `Fin (d_m + 1) × Fin (d_m + 1)`). -/
noncomputable def colInfoMax {I A B Z : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype Z]
    (V : I → DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B) (S : SubsetId) : ℝ :=
  1 + ∑ i : I, ∑ a : A, ∑ b : B, ∑ z : Z, |colInfoDensity (V i) P₁ P₂ S a b z|

lemma abs_colInfoDensity_le_colInfoMax {I A B Z : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype Z]
    (V : I → DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B) (S : SubsetId)
    (i : I) (a : A) (b : B) (z : Z) :
    |colInfoDensity (V i) P₁ P₂ S a b z| ≤ colInfoMax V P₁ P₂ S := by
  unfold colInfoMax
  have h1 : |colInfoDensity (V i) P₁ P₂ S a b z| ≤
      ∑ z' : Z, |colInfoDensity (V i) P₁ P₂ S a b z'| :=
    Finset.single_le_sum (f := fun z' => |colInfoDensity (V i) P₁ P₂ S a b z'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z)
  have h2 : (∑ z' : Z, |colInfoDensity (V i) P₁ P₂ S a b z'|) ≤
      ∑ b' : B, ∑ z' : Z, |colInfoDensity (V i) P₁ P₂ S a b' z'| :=
    Finset.single_le_sum (f := fun b' => ∑ z' : Z, |colInfoDensity (V i) P₁ P₂ S a b' z'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  have h3 : (∑ b' : B, ∑ z' : Z, |colInfoDensity (V i) P₁ P₂ S a b' z'|) ≤
      ∑ a' : A, ∑ b' : B, ∑ z' : Z, |colInfoDensity (V i) P₁ P₂ S a' b' z'| :=
    Finset.single_le_sum (f := fun a' => ∑ b' : B, ∑ z' : Z, |colInfoDensity (V i) P₁ P₂ S a' b' z'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have h4 : (∑ a' : A, ∑ b' : B, ∑ z' : Z, |colInfoDensity (V i) P₁ P₂ S a' b' z'|) ≤
      ∑ i' : I, ∑ a' : A, ∑ b' : B, ∑ z' : Z, |colInfoDensity (V i') P₁ P₂ S a' b' z'| :=
    Finset.single_le_sum (f := fun i' => ∑ a' : A, ∑ b' : B, ∑ z' : Z, |colInfoDensity (V i') P₁ P₂ S a' b' z'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

/-- McDiarmid/Hoeffding missed-hit bound for a sum of `k > 0` independent column experiments:
    if `K_bd ≥ |colInfoDensity|` everywhere and `μ = ∑_c E[colInfoDensity_c] ≥ τ + Δ` (`Δ ≥ 0`),
    then `Pr[∑_c colInfoDensity_c ≤ τ] ≤ exp(-2 * Δ² / (k * (2 * K_bd)²))`. -/
theorem multiCol_missed_hit_le (hmc : McDiarmid1989Input)
    {k : ℕ} (hk : 0 < k) {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z]
    [DecidableEq A] [DecidableEq B] [DecidableEq Z]
    (V : Fin k → DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B) (S : SubsetId)
    {K_bd : ℝ} (hK_pos : 0 < K_bd)
    (hK : ∀ (c : Fin k) (a : A) (b : B) (z : Z), |colInfoDensity (V c) P₁ P₂ S a b z| ≤ K_bd)
    (τ Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hmean : τ + Δ ≤ ∑ c : Fin k, distExpect ((V c).joint (P₁.prod P₂))
      (fun t => colInfoDensity (V c) P₁ P₂ S t.1.1 t.1.2 t.2)) :
    let P := piProdDist (fun c : Fin k => (V c).joint (P₁.prod P₂))
    let f : (Fin k → (A × B) × Z) → ℝ := fun ω =>
      ∑ c : Fin k, colInfoDensity (V c) P₁ P₂ S (ω c).1.1 (ω c).1.2 (ω c).2
    @distProb _ _ P (fun ω => f ω ≤ τ) (Classical.decPred _) ≤
      Real.exp (-2 * Δ ^ 2 / ((k : ℝ) * (2 * K_bd) ^ 2)) := by
  let P := piProdDist (fun c : Fin k => (V c).joint (P₁.prod P₂))
  let f : (Fin k → (A × B) × Z) → ℝ := fun ω =>
    ∑ c : Fin k, colInfoDensity (V c) P₁ P₂ S (ω c).1.1 (ω c).1.2 (ω c).2
  -- Expectation of `f` under `P` equals `∑ c, E_c[colInfoDensity]`
  have hE : distExpect P f = ∑ c : Fin k, distExpect ((V c).joint (P₁.prod P₂))
      (fun t => colInfoDensity (V c) P₁ P₂ S t.1.1 t.1.2 t.2) := by
    unfold distExpect f P
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    let Compl := {c' : Fin k // c' ≠ c}
    let e : (Fin k → (A × B) × Z) ≃ ((A × B) × Z) × (Compl → (A × B) × Z) :=
      { toFun := fun ω => (ω c, fun r => ω r.val)
        invFun := fun p c' => if h : c' = c then p.1 else p.2 ⟨c', h⟩
        left_inv := fun ω => by funext c'; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
        right_inv := fun ⟨t, r⟩ => by
          apply Prod.ext
          · simp
          · funext s; dsimp only; rw [dif_neg s.property] }
    rw [Fintype.sum_equiv e _ (fun p =>
        ((V c).joint (P₁.prod P₂)).pmf p.1 *
        (∏ s : Compl, ((V s.val).joint (P₁.prod P₂)).pmf (p.2 s)) *
        colInfoDensity (V c) P₁ P₂ S p.1.1.1 p.1.1.2 p.1.2)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      calc ∑ r : Compl → (A × B) × Z, ((V c).joint (P₁.prod P₂)).pmf t *
              (∏ s : Compl, ((V s.val).joint (P₁.prod P₂)).pmf (r s)) *
              colInfoDensity (V c) P₁ P₂ S t.1.1 t.1.2 t.2
          = ((V c).joint (P₁.prod P₂)).pmf t * colInfoDensity (V c) P₁ P₂ S t.1.1 t.1.2 t.2 *
              ∑ r : Compl → (A × B) × Z, ∏ s : Compl, ((V s.val).joint (P₁.prod P₂)).pmf (r s) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ((V c).joint (P₁.prod P₂)).pmf t * colInfoDensity (V c) P₁ P₂ S t.1.1 t.1.2 t.2 := by
            rw [← Fintype.prod_sum]
            have h1 : (∏ s : Compl, ∑ t' : (A × B) × Z, ((V s.val).joint (P₁.prod P₂)).pmf t') = 1 :=
              Finset.prod_eq_one fun s _ => ((V s.val).joint (P₁.prod P₂)).sum_one
            rw [h1, mul_one]
    · intro ω; dsimp only [e, piProdDist]
      have hsplit : (∏ c' : Fin k, ((V c').joint (P₁.prod P₂)).pmf (ω c')) =
          ((V c).joint (P₁.prod P₂)).pmf (ω c) *
          ∏ s : Compl, ((V s.val).joint (P₁.prod P₂)).pmf (ω s.val) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
        congr 1
        refine Finset.prod_bij (fun c' hc' => ⟨c', (Finset.mem_erase.mp hc').1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun s _ => ⟨s.val, Finset.mem_erase.mpr ⟨s.property, Finset.mem_univ _⟩, rfl⟩) (fun _ _ => rfl)
      rw [hsplit]; rfl
  -- Bounded differences `|f ω - f ω'| ≤ 2 * K_bd`
  have hdiff : ∀ (c : Fin k) (ω ω' : Fin k → (A × B) × Z),
      (∀ c' ≠ c, ω c' = ω' c') → |f ω - f ω'| ≤ 2 * K_bd := by
    intro c ω ω' hagree
    have hsub : f ω - f ω' =
        colInfoDensity (V c) P₁ P₂ S (ω c).1.1 (ω c).1.2 (ω c).2 -
        colInfoDensity (V c) P₁ P₂ S (ω' c).1.1 (ω' c).1.2 (ω' c).2 := by
      dsimp only [f]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c]
      · intro c' _ hne; rw [hagree c' hne, sub_self]
      · intro h; exact absurd (Finset.mem_univ c) h
    rw [hsub]
    have h1 := hK c (ω c).1.1 (ω c).1.2 (ω c).2
    have h2 := hK c (ω' c).1.1 (ω' c).1.2 (ω' c).2
    calc |colInfoDensity (V c) P₁ P₂ S (ω c).1.1 (ω c).1.2 (ω c).2 -
          colInfoDensity (V c) P₁ P₂ S (ω' c).1.1 (ω' c).1.2 (ω' c).2|
        ≤ |colInfoDensity (V c) P₁ P₂ S (ω c).1.1 (ω c).1.2 (ω c).2| +
          |colInfoDensity (V c) P₁ P₂ S (ω' c).1.1 (ω' c).1.2 (ω' c).2| := abs_sub _ _
      _ ≤ 2 * K_bd := by linarith
  -- Apply `hmc.lower_tail`!
  have hS_pos : (0 : ℝ) < ∑ _c : Fin k, (2 * K_bd) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  have hS_eq : (∑ _c : Fin k, (2 * K_bd) ^ 2) = (k : ℝ) * (2 * K_bd) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hmc_res := hmc.lower_tail (fun c : Fin k => (V c).joint (P₁.prod P₂)) f
    (fun _ => 2 * K_bd) (fun _ => by positivity) hdiff Δ hΔ hS_pos
  rw [hS_eq] at hmc_res
  refine le_trans ?_ hmc_res
  unfold distProb; refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2; linarith
  · exact P.nonneg ω
  · exact le_rfl

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
