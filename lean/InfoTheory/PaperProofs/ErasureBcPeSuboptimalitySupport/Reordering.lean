import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.TwoPhaseFinal

/-!
# Uncoded-First Codes, Reordering Lemma (Lemma 5), and Theorem 3 (`thm:uncoded`)

Formalizes Definition 2 (`UncodedFirstCode`), Lemma 5 (`lem:reorder`), and Theorem 3
(`thm:uncoded`) of *The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound for
Asymmetric Broadcast Erasure Channels With Feedback and Four or More Receivers*.

**Proof idea for Lemma 5 (`lemma_reordering`):**
On any erasure sequence `E : Fin n → Finset (Fin 4)` in which every packet is released during
the `n` slots (`allReleased`), reordering the `n` coordinates to place each packet's fresh slots
first (in fixed order `0, ..., Mtot m - 1`) followed by the coded (`*`) slots defines an
injective, `iidDist P n`-preserving map `Φ` onto valid two-phase erasure sequences. On the
complement event (some packet is never released), Part (b) of Definition 2 implies that packet
is unseen by all receivers, so by `uniform_unseen_coord_err` the original code errs with
probability at least `1/2`, giving `Pr[¬ allReleased] ≤ 8 * ufErrorProb P code`. Hence
reordering produces a length-`n` (and by trivial padding, length-`⌈(1 + δ) n⌉`) two-phase code
with error probability at most `9 * ufErrorProb P code`. Theorem 3 then follows immediately
from Proposition 1 (`prop_two_phase_converse`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ErasureBcPeSuboptimality

/-! ### Uncoded-First Codes (Definition 2) -/

section UncodedFirstDef

/-- Whether packet `idx` has been released strictly before slot `t : Fin n` under erasure-only
schedule `σ` and erasure prefix `E : Fin t.1 → Finset (Fin 4)`. -/
def isReleasedBefore {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (t : Fin n) (E : Fin t.1 → Finset (Fin 4)) (idx : Fin M) : Prop :=
  ∃ s : Fin t.1,
    σ ⟨s.1, lt_trans s.2 t.2⟩ (fun i => E ⟨i.1, lt_trans i.2 s.2⟩) = some idx ∧
    (E s).Nonempty

/-- A length-`n` **uncoded-first feedback code** (Definition 2) for packet counts `m` over `Fq`. -/
structure UncodedFirstCode (Fq : Type*) (n : ℕ) (m : Fin 4 → ℕ) where
  σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin (Mtot m))
  encStar : ∀ t : Fin n, Msg4 Fq m → (Fin t.1 → Finset (Fin 4)) → Fq
  /-- Part (a): a fresh slot schedules only an unreleased packet. -/
  h_fresh : ∀ (t : Fin n) (E : Fin t.1 → Finset (Fin 4)) (idx : Fin (Mtot m)),
    σ t E = some idx → ¬ isReleasedBefore σ t E idx
  /-- Part (b): a coded (`*`) slot depends only on `E^{t-1}` and previously released packets. -/
  h_causal : ∀ (t : Fin n) (E : Fin t.1 → Finset (Fin 4)) (M₁ M₂ : Msg4 Fq m),
    σ t E = none →
    (∀ idx : Fin (Mtot m), isReleasedBefore σ t E idx → pktVal m M₁ idx = pktVal m M₂ idx) →
    encStar t M₁ E = encStar t M₂ E
  dec0 : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → (Fin (m 0) → Fq)
  dec1 : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → (Fin (m 1) → Fq)
  dec2 : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → (Fin (m 2) → Fq)
  dec3 : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → (Fin (m 3) → Fq)

/-- Transmitted symbol at slot `t : Fin n` under an `UncodedFirstCode`. -/
def ufTx {Fq : Type*} {n : ℕ} {m : Fin 4 → ℕ}
    (code : UncodedFirstCode Fq n m) (M : Msg4 Fq m) (E : Fin n → Finset (Fin 4)) (t : Fin n) : Fq :=
  match code.σ t (fun i => E ⟨i.1, lt_trans i.2 t.2⟩) with
  | some idx => pktVal m M idx
  | none => code.encStar t M (fun i => E ⟨i.1, lt_trans i.2 t.2⟩)

/-- Channel output observed by receiver `k : Fin 4` under an `UncodedFirstCode`. -/
def ufObs {Fq : Type*} {n : ℕ} {m : Fin 4 → ℕ}
    (code : UncodedFirstCode Fq n m) (k : Fin 4) (M : Msg4 Fq m) (E : Fin n → Finset (Fin 4)) :
    Fin n → Option Fq :=
  fun t => if k ∈ E t then some (ufTx code M E t) else none

/-- Per-receiver error probability of an `UncodedFirstCode`. -/
noncomputable def ufRecvErr {Fq : Type*} [Fintype Fq] [Nonempty Fq] {n : ℕ} {m : Fin 4 → ℕ}
    (P : ReceptionLaw 4) (code : UncodedFirstCode Fq n m) (k : Fin 4) : ℝ :=
  let Q : ProbDist (Msg4 Fq m × (Fin n → Finset (Fin 4))) :=
    (ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)
  match k with
  | ⟨0, _⟩ => estErrorProb (Q.map fun p => (p.1.1, (ufObs code 0 p.1 p.2, p.2)))
      (fun o => code.dec0 o.1 o.2)
  | ⟨1, _⟩ => estErrorProb (Q.map fun p => (p.1.2.1, (ufObs code 1 p.1 p.2, p.2)))
      (fun o => code.dec1 o.1 o.2)
  | ⟨2, _⟩ => estErrorProb (Q.map fun p => (p.1.2.2.1, (ufObs code 2 p.1 p.2, p.2)))
      (fun o => code.dec2 o.1 o.2)
  | ⟨3, _⟩ => estErrorProb (Q.map fun p => (p.1.2.2.2, (ufObs code 3 p.1 p.2, p.2)))
      (fun o => code.dec3 o.1 o.2)

/-- Maximum per-receiver error probability of an `UncodedFirstCode`. -/
noncomputable def ufErrorProb {Fq : Type*} [Fintype Fq] [Nonempty Fq] {n : ℕ} {m : Fin 4 → ℕ}
    (P : ReceptionLaw 4) (code : UncodedFirstCode Fq n m) : ℝ :=
  max (max (ufRecvErr P code 0) (ufRecvErr P code 1))
      (max (ufRecvErr P code 2) (ufRecvErr P code 3))

lemma ufRecvErr_le {Fq : Type*} [Fintype Fq] [Nonempty Fq] {n : ℕ} {m : Fin 4 → ℕ}
    (P : ReceptionLaw 4) (code : UncodedFirstCode Fq n m) (k : Fin 4) :
    ufRecvErr P code k ≤ ufErrorProb P code := by
  unfold ufErrorProb
  fin_cases k
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Whether packet `idx` is released during the `n` slots of `E` under schedule `σ`. -/
def isReleased {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) (idx : Fin M) : Prop :=
  ∃ t : Fin n, σ t (fun i => E ⟨i.1, lt_trans i.2 t.2⟩) = some idx ∧ (E t).Nonempty

/-- Event that every packet `idx : Fin M` is released during the `n` slots of `E`. -/
def allReleased {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) : Prop :=
  ∀ idx : Fin M, isReleased σ E idx

end UncodedFirstDef

/-! ### Unreleased-Packet Error Bound -/

section UnreleasedBound

/-- If packet `idx` is not released in `E`, then `ufObs code k M E` does not depend on `pktVal m M idx`. -/
lemma ufObs_eq_of_unreleased {Fq : Type*} {n : ℕ} {m : Fin 4 → ℕ}
    (code : UncodedFirstCode Fq n m) (k : Fin 4) (E : Fin n → Finset (Fin 4))
    (idx₀ : Fin (Mtot m)) (hunrel : ¬ isReleased code.σ E idx₀)
    (M₁ M₂ : Msg4 Fq m) (hagree : ∀ idx, idx ≠ idx₀ → pktVal m M₁ idx = pktVal m M₂ idx) :
    ufObs code k M₁ E = ufObs code k M₂ E := by
  funext t
  unfold ufObs
  split_ifs with hk
  · congr 1
    unfold ufTx
    cases hσ : code.σ t (fun i => E ⟨i.1, lt_trans i.2 t.2⟩) with
    | some idx =>
      have hne : idx ≠ idx₀ := by
        intro hEq; subst hEq
        exact hunrel ⟨t, hσ, ⟨k, hk⟩⟩
      exact hagree idx hne
    | none =>
      refine code.h_causal t _ M₁ M₂ hσ fun idx hrel => ?_
      have hne : idx ≠ idx₀ := by
        intro hEq; subst hEq
        rcases hrel with ⟨s, hsσ, hsne⟩
        exact hunrel ⟨⟨s.1, lt_trans s.2 t.2⟩, hsσ, hsne⟩
      exact hagree idx hne
  · rfl

open Classical in
private lemma estErrorProb_map_eq_reord {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : ProbDist α) (f : α → β × γ) (d : γ → β) :
    estErrorProb (μ.map f) d = ∑ a : α, if d (f a).2 ≠ (f a).1 then μ.pmf a else 0 := by
  unfold estErrorProb ProbDist.map; dsimp only
  trans (∑ xy : β × γ, ∑ a : α, if d xy.2 ≠ xy.1 then (if f a = xy then μ.pmf a else 0) else 0)
  · refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases h : d xy.2 ≠ xy.1
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [if_pos h]
      by_cases hfa : f a = xy
      · rw [if_pos hfa, if_pos hfa]
      · rw [if_neg hfa, if_neg hfa]
    · rw [if_neg h]
      symm
      exact Finset.sum_eq_zero fun a _ => if_neg h
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · by_cases h : d (f a).2 ≠ (f a).1
      · rw [if_pos h, if_pos h, if_pos rfl]
      · rw [if_neg h, if_neg h]
    · intro xy _ hne
      by_cases h : d xy.2 ≠ xy.1
      · rw [if_pos h, if_neg hne.symm]
      · rw [if_neg h]
    · intro hm; exact absurd (Finset.mem_univ _) hm

open Classical in
/-- Probability that some packet is unreleased is at most `8 * ufErrorProb P code`. -/
lemma prob_not_allReleased_le.{u} {Fq : Type u} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    {n : ℕ} {m : Fin 4 → ℕ} (P : ReceptionLaw 4) (code : UncodedFirstCode Fq n m) :
    letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    (∑ E : Fin n → Finset (Fin 4),
      if ¬ allReleased code.σ E then (iidDist P n).pmf E else 0) ≤
      8 * ufErrorProb P code := by
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  -- For each session `k`, bound `Pr[∃ j : Fin (m k), ¬ isReleased code.σ E (globalIdx m k j)] ≤ 2 * ufRecvErr P code k`.
  have hsess : ∀ {β : Type u} [Fintype β] [Nonempty β]
      (k : Fin 4) (e : Msg4 Fq m ≃ (Fin (m k) → Fq) × β)
      (he_pkt : ∀ (x : Fin (m k) → Fq) (b : β) (j₀ : Fin (m k)) (v : Fq) (idx : Fin (Mtot m)),
        idx ≠ globalIdx m k j₀ →
        pktVal m (e.symm (Function.update x j₀ v, b)) idx = pktVal m (e.symm (x, b)) idx)
      (dec : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → (Fin (m k) → Fq)),
      (∑ E : Fin n → Finset (Fin 4),
        if ∃ j : Fin (m k), ¬ isReleased code.σ E (globalIdx m k j) then (iidDist P n).pmf E else 0) ≤
      2 * estErrorProb
        (((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)).map
          fun p => ((e p.1).1, (ufObs code k p.1 p.2, p.2)))
        (fun o => dec o.1 o.2) := by
    intro β _ _ k e he_pkt dec
    let Q := (ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)
    have herr_eq :
        estErrorProb (Q.map fun p => ((e p.1).1, (ufObs code k p.1 p.2, p.2))) (fun o => dec o.1 o.2) =
        ∑ E : Fin n → Finset (Fin 4), (iidDist P n).pmf E *
          (∑ M : Msg4 Fq m, if dec (ufObs code k M E) E ≠ (e M).1 then (ProbDist.uniform (α := Msg4 Fq m)).pmf M else 0) := by
      rw [estErrorProb_map_eq_reord, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by
        dsimp only [Q, ProbDist.prod]
        split_ifs <;> ring
    rw [herr_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun E _ => ?_
    by_cases hex : ∃ j : Fin (m k), ¬ isReleased code.σ E (globalIdx m k j)
    · simp only [hex, ite_true]
      rcases hex with ⟨j₀, hj₀⟩
      suffices hinner : (1 / 2 : ℝ) ≤
          ∑ M : Msg4 Fq m, if dec (ufObs code k M E) E ≠ (e M).1 then (ProbDist.uniform (α := Msg4 Fq m)).pmf M else 0 by
        nlinarith [(iidDist P n).nonneg E]
      have hcard_eq : (Fintype.card (Msg4 Fq m) : ℝ) =
          (Fintype.card (Fin (m k) → Fq) : ℝ) * (Fintype.card β : ℝ) := by
        rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
      have hcard_pos : (0 : ℝ) < (Fintype.card (Msg4 Fq m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hsum_e : (∑ M : Msg4 Fq m, if dec (ufObs code k M E) E ≠ (e M).1 then (1 : ℝ) else 0) =
          ∑ b : β, ((Finset.univ.filter (fun x : Fin (m k) → Fq => dec (ufObs code k (e.symm (x, b)) E) E ≠ x)).card : ℝ) := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => by simp [Equiv.apply_symm_apply]
      have hge : (1 / 2 : ℝ) * (Fintype.card (Msg4 Fq m) : ℝ) ≤
          ∑ M : Msg4 Fq m, if dec (ufObs code k M E) E ≠ (e M).1 then (1 : ℝ) else 0 := by
        rw [hsum_e, hcard_eq]
        calc (1 / 2 : ℝ) * ((Fintype.card (Fin (m k) → Fq) : ℝ) * (Fintype.card β : ℝ))
            = ∑ _b : β, (1 / 2 : ℝ) * (Fintype.card (Fin (m k) → Fq) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ ∑ b : β, ((Finset.univ.filter (fun x : Fin (m k) → Fq => dec (ufObs code k (e.symm (x, b)) E) E ≠ x)).card : ℝ) :=
              Finset.sum_le_sum fun b _ =>
                uniform_unseen_coord_err hq j₀ (fun x => ufObs code k (e.symm (x, b)) E)
                  (fun x v => ufObs_eq_of_unreleased code k E (globalIdx m k j₀) hj₀ _ _ (he_pkt x b j₀ v))
                  (fun y => dec y E)
      have hunif : (∑ M : Msg4 Fq m, if dec (ufObs code k M E) E ≠ (e M).1 then (ProbDist.uniform (α := Msg4 Fq m)).pmf M else 0) =
          (∑ M : Msg4 Fq m, if dec (ufObs code k M E) E ≠ (e M).1 then (1 : ℝ) else 0) / (Fintype.card (Msg4 Fq m) : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun M _ => by unfold ProbDist.uniform; split_ifs <;> simp
      rw [hunif, le_div_iff₀ hcard_pos]; exact hge
    · simp only [hex, ite_false]
      refine mul_nonneg (by norm_num) (mul_nonneg ((iidDist P n).nonneg E) ?_)
      exact Finset.sum_nonneg fun M _ => by
        split_ifs
        · exact (ProbDist.uniform (α := Msg4 Fq m)).nonneg M
        · exact le_rfl
  -- Apply `hsess` to each of the 4 sessions and union-bound!
  have hs0 : (∑ E : Fin n → Finset (Fin 4),
      if ∃ j : Fin (m 0), ¬ isReleased code.σ E (globalIdx m 0 j) then (iidDist P n).pmf E else 0) ≤
      2 * ufRecvErr P code 0 := by
    refine hsess 0 (Equiv.refl _) (fun x b j₀ v idx hne => ?_) code.dec0
    unfold pktVal; split_ifs with h0
    · have hne' : (⟨idx.1, h0⟩ : Fin (m 0)) ≠ j₀ := fun hEq =>
        hne (Fin.ext (by simp [globalIdx]; exact congrArg Fin.val hEq))
      simp [Function.update_of_ne hne']
    · rfl
    · rfl
    · rfl
  have hs1 : (∑ E : Fin n → Finset (Fin 4),
      if ∃ j : Fin (m 1), ¬ isReleased code.σ E (globalIdx m 1 j) then (iidDist P n).pmf E else 0) ≤
      2 * ufRecvErr P code 1 := by
    let e : Msg4 Fq m ≃ (Fin (m 1) → Fq) × ((Fin (m 0) → Fq) × (Fin (m 2) → Fq) × (Fin (m 3) → Fq)) :=
      { toFun := fun M => (M.2.1, (M.1, M.2.2.1, M.2.2.2))
        invFun := fun p => (p.2.1, p.1, p.2.2.1, p.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
    refine hsess 1 e (fun x b j₀ v idx hne => ?_) code.dec1
    unfold pktVal; dsimp only [e]; split_ifs with h0 h1
    · rfl
    · have hne' : (⟨idx.1 - m 0, by omega⟩ : Fin (m 1)) ≠ j₀ := fun hEq =>
        hne (Fin.ext (by
          have hv := congrArg Fin.val hEq
          dsimp only at hv
          simp only [globalIdx]; omega))
      simp [Function.update_of_ne hne']
    · rfl
    · rfl
  have hs2 : (∑ E : Fin n → Finset (Fin 4),
      if ∃ j : Fin (m 2), ¬ isReleased code.σ E (globalIdx m 2 j) then (iidDist P n).pmf E else 0) ≤
      2 * ufRecvErr P code 2 := by
    let e : Msg4 Fq m ≃ (Fin (m 2) → Fq) × ((Fin (m 0) → Fq) × (Fin (m 1) → Fq) × (Fin (m 3) → Fq)) :=
      { toFun := fun M => (M.2.2.1, (M.1, M.2.1, M.2.2.2))
        invFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
    refine hsess 2 e (fun x b j₀ v idx hne => ?_) code.dec2
    unfold pktVal; dsimp only [e]; split_ifs with h0 h1 h2
    · rfl
    · rfl
    · have hne' : (⟨idx.1 - (m 0 + m 1), by omega⟩ : Fin (m 2)) ≠ j₀ := fun hEq =>
        hne (Fin.ext (by
          have hv := congrArg Fin.val hEq
          dsimp only at hv
          simp only [globalIdx]; omega))
      simp [Function.update_of_ne hne']
    · rfl
  have hs3 : (∑ E : Fin n → Finset (Fin 4),
      if ∃ j : Fin (m 3), ¬ isReleased code.σ E (globalIdx m 3 j) then (iidDist P n).pmf E else 0) ≤
      2 * ufRecvErr P code 3 := by
    let e : Msg4 Fq m ≃ (Fin (m 3) → Fq) × ((Fin (m 0) → Fq) × (Fin (m 1) → Fq) × (Fin (m 2) → Fq)) :=
      { toFun := fun M => (M.2.2.2, (M.1, M.2.1, M.2.2.1))
        invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
    refine hsess 3 e (fun x b j₀ v idx hne => ?_) code.dec3
    unfold pktVal; dsimp only [e]; split_ifs with h0 h1 h2
    · rfl
    · rfl
    · rfl
    · have hlt3 : idx.1 - (m 0 + m 1 + m 2) < m 3 := by
        have hlt := idx.2; unfold Mtot at hlt; omega
      have hne' : (⟨idx.1 - (m 0 + m 1 + m 2), hlt3⟩ : Fin (m 3)) ≠ j₀ := fun hEq =>
        hne (Fin.ext (by
          have hv := congrArg Fin.val hEq
          dsimp only at hv
          simp only [globalIdx]; omega))
      simp [Function.update_of_ne hne']
  -- Union bound over the 4 sessions:
  have hunion : (∑ E : Fin n → Finset (Fin 4), if ¬ allReleased code.σ E then (iidDist P n).pmf E else 0) ≤
      (∑ E : Fin n → Finset (Fin 4), if ∃ j : Fin (m 0), ¬ isReleased code.σ E (globalIdx m 0 j) then (iidDist P n).pmf E else 0) +
      (∑ E : Fin n → Finset (Fin 4), if ∃ j : Fin (m 1), ¬ isReleased code.σ E (globalIdx m 1 j) then (iidDist P n).pmf E else 0) +
      (∑ E : Fin n → Finset (Fin 4), if ∃ j : Fin (m 2), ¬ isReleased code.σ E (globalIdx m 2 j) then (iidDist P n).pmf E else 0) +
      (∑ E : Fin n → Finset (Fin 4), if ∃ j : Fin (m 3), ¬ isReleased code.σ E (globalIdx m 3 j) then (iidDist P n).pmf E else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun E _ => ?_
    have hnn := (iidDist P n).nonneg E
    by_cases hall : allReleased code.σ E
    · simp only [hall, not_true_eq_false, ite_false]
      have h0 : 0 ≤ if ∃ j : Fin (m 0), ¬ isReleased code.σ E (globalIdx m 0 j) then (iidDist P n).pmf E else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
      have h1 : 0 ≤ if ∃ j : Fin (m 1), ¬ isReleased code.σ E (globalIdx m 1 j) then (iidDist P n).pmf E else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
      have h2 : 0 ≤ if ∃ j : Fin (m 2), ¬ isReleased code.σ E (globalIdx m 2 j) then (iidDist P n).pmf E else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
      have h3 : 0 ≤ if ∃ j : Fin (m 3), ¬ isReleased code.σ E (globalIdx m 3 j) then (iidDist P n).pmf E else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
      linarith
    · simp only [hall, not_false_eq_true, ite_true]
      have hex : ∃ idx : Fin (Mtot m), ¬ isReleased code.σ E idx := by
        unfold allReleased at hall; push_neg at hall; exact hall
      rcases hex with ⟨idx, hidx⟩
      have h0nn : 0 ≤ if ∃ j : Fin (m 0), ¬ isReleased code.σ E (globalIdx m 0 j) then (iidDist P n).pmf E else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
      have h1nn : 0 ≤ if ∃ j : Fin (m 1), ¬ isReleased code.σ E (globalIdx m 1 j) then (iidDist P n).pmf E else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
      have h2nn : 0 ≤ if ∃ j : Fin (m 2), ¬ isReleased code.σ E (globalIdx m 2 j) then (iidDist P n).pmf E else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
      have h3nn : 0 ≤ if ∃ j : Fin (m 3), ¬ isReleased code.σ E (globalIdx m 3 j) then (iidDist P n).pmf E else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
      by_cases c0 : idx.1 < m 0
      · have heq : globalIdx m 0 ⟨idx.1, c0⟩ = idx := Fin.ext (by simp [globalIdx])
        have h : ∃ j : Fin (m 0), ¬ isReleased code.σ E (globalIdx m 0 j) :=
          ⟨⟨idx.1, c0⟩, by rw [heq]; exact hidx⟩
        simp only [h, ite_true]; linarith
      · by_cases c1 : idx.1 < m 0 + m 1
        · have heq : globalIdx m 1 ⟨idx.1 - m 0, by omega⟩ = idx := Fin.ext (by simp [globalIdx]; omega)
          have h : ∃ j : Fin (m 1), ¬ isReleased code.σ E (globalIdx m 1 j) :=
            ⟨⟨idx.1 - m 0, by omega⟩, by rw [heq]; exact hidx⟩
          simp only [h, ite_true]; linarith
        · by_cases c2 : idx.1 < m 0 + m 1 + m 2
          · have heq : globalIdx m 2 ⟨idx.1 - (m 0 + m 1), by omega⟩ = idx := Fin.ext (by simp [globalIdx]; omega)
            have h : ∃ j : Fin (m 2), ¬ isReleased code.σ E (globalIdx m 2 j) :=
              ⟨⟨idx.1 - (m 0 + m 1), by omega⟩, by rw [heq]; exact hidx⟩
            simp only [h, ite_true]; linarith
          · have hlt3 : idx.1 - (m 0 + m 1 + m 2) < m 3 := by
              have hlt := idx.2; unfold Mtot at hlt; omega
            have heq : globalIdx m 3 ⟨idx.1 - (m 0 + m 1 + m 2), hlt3⟩ = idx := Fin.ext (by simp [globalIdx]; omega)
            have h : ∃ j : Fin (m 3), ¬ isReleased code.σ E (globalIdx m 3 j) :=
              ⟨⟨idx.1 - (m 0 + m 1 + m 2), hlt3⟩, by rw [heq]; exact hidx⟩
            simp only [h, ite_true]; linarith
  linarith [ufRecvErr_le P code 0, ufRecvErr_le P code 1, ufRecvErr_le P code 2, ufRecvErr_le P code 3]

end UnreleasedBound

/-! ### Coordinate Reordering Bijection and Reordered Two-Phase Code (Lemma 5) -/

section ReorderingConstruction

/-- Tag of slot `t : Fin n` under schedule `σ` and erasure sequence `E`:
`some idx` for a fresh slot of packet `idx`, `none` for a coded (`*`) slot. -/
def slotTag {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) (t : Fin n) : Option (Fin M) :=
  σ t (fun i => E ⟨i.1, lt_trans i.2 t.2⟩)

/-- List of fresh slots for packet `idx`, in increasing time order. -/
def freshSlots {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) (idx : Fin M) : List (Fin n) :=
  (List.finRange n).filter (fun t => decide (slotTag σ E t = some idx))

/-- List of coded (`*`) slots, in increasing time order. -/
def codedSlots {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) : List (Fin n) :=
  (List.finRange n).filter (fun t => decide (slotTag σ E t = none))

/-- Reordered list of all `n` slot indices: fresh slots for `0, ..., M-1`, then coded slots. -/
def reorderList {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) : List (Fin n) :=
  ((List.finRange M).flatMap (freshSlots σ E)) ++ codedSlots σ E

lemma reorderList_nodup {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) :
    (reorderList σ E).Nodup := by
  unfold reorderList
  rw [List.nodup_append]
  refine ⟨?_, (List.nodup_finRange n).filter _, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun idx _ => (List.nodup_finRange n).filter _, ?_⟩
    exact (List.nodup_finRange M).imp fun {a b} hab => List.disjoint_left.mpr fun t ha hb => by
      simp only [freshSlots, List.mem_filter] at ha hb
      have h1 := of_decide_eq_true ha.2
      have h2 := of_decide_eq_true hb.2
      rw [h1] at h2
      exact hab (Option.some.inj h2)
  · intro t ht1 s ht2 hEq
    subst hEq
    rw [List.mem_flatMap] at ht1
    rcases ht1 with ⟨idx, _, hidx⟩
    simp only [freshSlots, codedSlots, List.mem_filter] at hidx ht2
    have h1 := of_decide_eq_true hidx.2
    have h2 := of_decide_eq_true ht2.2
    rw [h1] at h2; simp at h2

lemma mem_reorderList {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) (t : Fin n) :
    t ∈ reorderList σ E := by
  unfold reorderList
  rw [List.mem_append, List.mem_flatMap]
  cases h : slotTag σ E t with
  | some idx =>
    left
    refine ⟨idx, List.mem_finRange idx, ?_⟩
    unfold freshSlots; rw [List.mem_filter]
    exact ⟨List.mem_finRange t, decide_eq_true h⟩
  | none =>
    right
    unfold codedSlots; rw [List.mem_filter]
    exact ⟨List.mem_finRange t, decide_eq_true h⟩

lemma reorderList_length {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) :
    (reorderList σ E).length = n := by
  have hnd := reorderList_nodup σ E
  have hcard : (reorderList σ E).length = (reorderList σ E).toFinset.card :=
    (List.toFinset_card_of_nodup hnd).symm
  rw [hcard]
  have huniv : (reorderList σ E).toFinset = Finset.univ := by
    ext t; simp [mem_reorderList σ E t]
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Permutation `Fin n ≃ Fin n` sending position `s` in the reordered sequence to its original slot
index `(reorderList σ E)[s]`. -/
noncomputable def reorderPerm {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun s : Fin n => (reorderList σ E)[s.1]'(by rw [reorderList_length]; exact s.2))
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun s₁ s₂ hEq => ?_, rfl⟩
      exact Fin.ext ((List.Nodup.getElem_inj_iff (reorderList_nodup σ E)).mp hEq))

/-- Reordered length-`n` erasure sequence `E' = E ∘ reorderPerm σ E`. -/
noncomputable def reorderE {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) : Fin n → Finset (Fin 4) :=
  fun s => E (reorderPerm σ E s)

/-- `reorderE` preserves `iidDist P n` pointwise! -/
lemma iidDist_reorderE (P : ReceptionLaw 4) {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (E : Fin n → Finset (Fin 4)) :
    (iidDist P n).pmf (reorderE σ E) = (iidDist P n).pmf E := by
  unfold iidDist reorderE; dsimp only
  exact Equiv.prod_comp (reorderPerm σ E) (fun t => P.pmf (E t))

/-- Split a Phase-1 erasure prefix `h : Fin n1 → Finset (Fin 4)` into `M` runs of erasure patterns,
each ending at the corresponding nonempty slot of `h`. -/
def phase1Runs (M : ℕ) {n1 : ℕ} (h : Fin n1 → Finset (Fin 4)) : Fin M → List (Finset (Fin 4)) :=
  fun idx =>
    let slots := nonemptySlots h
    if hi : idx.1 < slots.length then
      let stop := (slots[idx.1]'hi).1 + 1
      let start := if h0 : idx.1 = 0 then 0 else (slots[idx.1 - 1]'(by omega)).1 + 1
      (List.finRange n1).filterMap (fun t => if start ≤ t.1 ∧ t.1 < stop then some (h t) else none)
    else []

/-- Causal step-by-step simulator reconstructing the original schedule's erasure sequence `E_sim`
and tracking how many entries of each packet's Phase-1 run and of the Phase-2 suffix have been
consumed. After `k ≤ n` steps, returns `(E_sim : Fin k → Finset (Fin 4), usedFresh, usedCoded,
codedSlotPos)` where `codedSlotPos` maps each simulated slot `t < k` to either `none` (fresh) or
`some c` (the `c`-th coded slot). -/
def simState {n M : ℕ}
    (σ : ∀ t : Fin n, (Fin t.1 → Finset (Fin 4)) → Option (Fin M))
    (runs : Fin M → List (Finset (Fin 4)))
    (coded : List (Finset (Fin 4))) :
    ∀ k : ℕ, k ≤ n →
      (Fin k → Finset (Fin 4)) × (Fin M → ℕ) × ℕ × (Fin k → Option ℕ)
  | 0, _ => (Fin.elim0, fun _ => 0, 0, Fin.elim0)
  | k + 1, hk =>
    let ⟨Epre, uF, uC, cPos⟩ := simState σ runs coded k (Nat.le_of_succ_le hk)
    let tag := σ ⟨k, hk⟩ Epre
    match tag with
    | some idx =>
      let pat := (runs idx).getD (uF idx) ∅
      (fun i => if hi : i.1 < k then Epre ⟨i.1, hi⟩ else pat,
       Function.update uF idx (uF idx + 1),
       uC,
       fun i => if hi : i.1 < k then cPos ⟨i.1, hi⟩ else none)
    | none =>
      let pat := coded.getD uC ∅
      (fun i => if hi : i.1 < k then Epre ⟨i.1, hi⟩ else pat,
       uF,
       uC + 1,
       fun i => if hi : i.1 < k then cPos ⟨i.1, hi⟩ else some uC)

/-- Helper: in an uncoded-first code, if `allReleased code.σ E` holds, then for every `idx`,
`freshSlots code.σ E idx` is nonempty, its last element is the unique nonempty slot in `freshSlots`,
and all earlier elements have `E t = ∅`. -/
lemma freshSlots_release_structure {Fq : Type*} {n : ℕ} {m : Fin 4 → ℕ}
    (code : UncodedFirstCode Fq n m) (E : Fin n → Finset (Fin 4))
    (hrel : allReleased code.σ E) (idx : Fin (Mtot m)) :
    ∃ t_rel : Fin n,
      t_rel ∈ freshSlots code.σ E idx ∧
      (E t_rel).Nonempty ∧
      (∀ t ∈ freshSlots code.σ E idx, t ≠ t_rel → E t = ∅) ∧
      (∀ t ∈ freshSlots code.σ E idx, t.1 ≤ t_rel.1) := by
  obtain ⟨t_rel, hσ_rel, hne_rel⟩ := hrel idx
  refine ⟨t_rel, ?_, hne_rel, ?_, ?_⟩
  · unfold freshSlots; rw [List.mem_filter]
    exact ⟨List.mem_finRange t_rel, decide_eq_true hσ_rel⟩
  · intro t ht hne_t
    unfold freshSlots at ht; rw [List.mem_filter] at ht
    have hσ_t : slotTag code.σ E t = some idx := of_decide_eq_true ht.2
    by_contra hEne
    have hne' : (E t).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEne
    rcases lt_or_gt_of_ne (fun h => hne_t (Fin.ext h)) with hlt | hgt
    · -- `t < t_rel`, so `idx` is already released before `t_rel`, contradicting `code.h_fresh`!
      exact code.h_fresh t_rel _ idx hσ_rel ⟨⟨t.1, hlt⟩, hσ_t, hne'⟩
    · -- `t_rel < t`, so `idx` is already released before `t`, contradicting `code.h_fresh`!
      exact code.h_fresh t _ idx hσ_t ⟨⟨t_rel.1, hgt⟩, hσ_rel, hne_rel⟩
  · intro t ht
    unfold freshSlots at ht; rw [List.mem_filter] at ht
    have hσ_t : slotTag code.σ E t = some idx := of_decide_eq_true ht.2
    by_contra hgt
    have hlt : t_rel.1 < t.1 := Nat.lt_of_not_ge hgt
    exact code.h_fresh t _ idx hσ_t ⟨⟨t_rel.1, hlt⟩, hσ_rel, hne_rel⟩

/-- On `allReleased code.σ E`, `reorderE code.σ E` completes Phase 1 at length
`n1 = ((List.finRange (Mtot m)).flatMap (freshSlots code.σ E)).length`, and `phase1Runs`
recovers `(freshSlots code.σ E idx).map E` for every `idx`. -/
lemma reorderE_phase1_props {Fq : Type*} {n : ℕ} {m : Fin 4 → ℕ}
    (code : UncodedFirstCode Fq n m) (E : Fin n → Finset (Fin 4))
    (hrel : allReleased code.σ E) :
    let E' := reorderE code.σ E
    let n1 := ((List.finRange (Mtot m)).flatMap (freshSlots code.σ E)).length
    phase1Done (Mtot m) E' ∧
    phase1Len (Mtot m) E' = n1 ∧
    (∀ idx : Fin (Mtot m),
      phase1Runs (Mtot m) (extractPrefix (Mtot m) E').2 idx = (freshSlots code.σ E idx).map E) ∧
    (List.ofFn (extractSuffix (Mtot m) E') = (codedSlots code.σ E).map E) := by
  classical
  dsimp only
  let E' := reorderE code.σ E
  let F := (List.finRange (Mtot m)).flatMap (freshSlots code.σ E)
  let n1 := F.length
  have hn1_le : n1 ≤ n := by
    have hlen := reorderList_length code.σ E
    unfold reorderList at hlen
    rw [List.length_append] at hlen; dsimp only [n1, F]; omega
  -- In each `freshSlots code.σ E idx`, the unique nonempty slot is the LAST element!
  have hlast_ne : ∀ idx : Fin (Mtot m),
      0 < (freshSlots code.σ E idx).length ∧
      (∀ p (hp : p < (freshSlots code.σ E idx).length),
        (E ((freshSlots code.σ E idx)[p]'hp)).Nonempty ↔ p = (freshSlots code.σ E idx).length - 1) := by
    intro idx
    obtain ⟨t_rel, hmem, hne, hzero, hmax⟩ := freshSlots_release_structure code E hrel idx
    obtain ⟨p_rel, hp_rel, hget_rel⟩ := List.getElem_of_mem hmem
    have hsorted : (freshSlots code.σ E idx).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange n).filter _
    have hp_last : p_rel = (freshSlots code.σ E idx).length - 1 := by
      by_contra hne_p
      have hlt_p : p_rel < (freshSlots code.σ E idx).length - 1 := by omega
      have hlt_v := List.pairwise_iff_getElem.mp hsorted p_rel ((freshSlots code.σ E idx).length - 1)
        hp_rel (by omega) hlt_p
      rw [hget_rel] at hlt_v
      have hle := hmax _ (List.getElem_mem (h := show (freshSlots code.σ E idx).length - 1 < (freshSlots code.σ E idx).length by omega))
      exact absurd hlt_v (not_lt.mpr hle)
    refine ⟨by omega, fun p hp => ?_⟩
    constructor
    · intro hne_p
      by_contra hne_last
      have hne_t : (freshSlots code.σ E idx)[p]'hp ≠ t_rel := by
        intro hEq
        have hnd : (freshSlots code.σ E idx).Nodup := (List.nodup_finRange n).filter _
        rw [← hget_rel] at hEq
        have := (List.Nodup.getElem_inj_iff hnd).mp hEq
        omega
      have hz := hzero _ (List.getElem_mem _) hne_t
      rw [hz] at hne_p; exact Finset.not_nonempty_empty hne_p
    · intro hp_eq
      have : (freshSlots code.σ E idx)[p]'hp = t_rel := by
        rw [← hget_rel]; congr 1; omega
      rw [this]; exact hne
  -- Compute the cumulative lengths `cumLen k` of the first `k` blocks in `F`.
  let cumLen (k : ℕ) : ℕ :=
    ((List.finRange (Mtot m)).take k).foldl (fun acc idx => acc + (freshSlots code.σ E idx).length) 0
  have hcum_step : ∀ (k : ℕ) (hk : k < Mtot m),
      cumLen (k + 1) = cumLen k + (freshSlots code.σ E ⟨k, hk⟩).length := by
    intro k hk
    dsimp only [cumLen]
    have htake : (List.finRange (Mtot m)).take (k + 1) =
        (List.finRange (Mtot m)).take k ++ [⟨k, hk⟩] := by
      rw [List.take_succ, List.getElem?_eq_getElem (by simp; exact hk), List.getElem_finRange]
      simp
    rw [htake, List.foldl_append]; rfl
  have hcum_end : cumLen (Mtot m) = n1 := by
    dsimp only [cumLen, n1, F]
    rw [List.take_of_length_le (by simp)]
    have hfold : ∀ (l : List (Fin (Mtot m))) (a : ℕ),
        l.foldl (fun acc idx => acc + (freshSlots code.σ E idx).length) a =
        a + (l.flatMap (freshSlots code.σ E)).length := by
      intro l; induction l with
      | nil => intro a; simp
      | cons x xs ih => intro a; simp [List.foldl_cons, ih, Nat.add_assoc]
    simpa using hfold (List.finRange (Mtot m)) 0
  have hcum_step' : ∀ idx : Fin (Mtot m),
      cumLen (idx.1 + 1) = cumLen idx.1 + (freshSlots code.σ E idx).length :=
    fun idx => by simpa [Fin.eta] using hcum_step idx.1 idx.2
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ Mtot m → cumLen a ≤ cumLen b := by
    intro a b hab hb
    induction b with
    | zero => exact le_of_eq (congrArg cumLen (by omega))
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have := hcum_step b (by omega); have := ih (by omega) (by omega); omega
  -- Identify `F[pos]` for `cumLen idx.1 ≤ pos < cumLen (idx.1 + 1)`:
  have hF_get : ∀ (idx : Fin (Mtot m)) (p : ℕ) (hp : p < (freshSlots code.σ E idx).length),
      ∃ hpos : cumLen idx.1 + p < F.length,
        F[cumLen idx.1 + p]'hpos = (freshSlots code.σ E idx)[p]'hp := by
    intro idx p hp
    have hsplit : F =
        ((List.finRange (Mtot m)).take idx.1).flatMap (freshSlots code.σ E) ++
        freshSlots code.σ E idx ++
        ((List.finRange (Mtot m)).drop (idx.1 + 1)).flatMap (freshSlots code.σ E) := by
      have hfr : List.finRange (Mtot m) =
          (List.finRange (Mtot m)).take idx.1 ++ [idx] ++ (List.finRange (Mtot m)).drop (idx.1 + 1) := by
        have h1 := List.take_append_drop idx.1 (List.finRange (Mtot m))
        have h2 : (List.finRange (Mtot m)).drop idx.1 = idx :: (List.finRange (Mtot m)).drop (idx.1 + 1) := by
          have hlt : idx.1 < (List.finRange (Mtot m)).length := by simp
          rw [← List.cons_getElem_drop_succ (h := hlt)]
          simp [List.getElem_finRange]
        rw [h2] at h1
        simpa [List.append_assoc] using h1.symm
      dsimp only [F]; conv_lhs => rw [hfr]
      simp [List.flatMap_append]
    have hlen_pre : (((List.finRange (Mtot m)).take idx.1).flatMap (freshSlots code.σ E)).length = cumLen idx.1 := by
      dsimp only [cumLen]
      have hfold : ∀ (l : List (Fin (Mtot m))) (a : ℕ),
          l.foldl (fun acc i => acc + (freshSlots code.σ E i).length) a =
          a + (l.flatMap (freshSlots code.σ E)).length := by
        intro l; induction l with
        | nil => intro a; simp
        | cons x xs ih => intro a; simp [List.foldl_cons, ih, Nat.add_assoc]
      simpa using (hfold ((List.finRange (Mtot m)).take idx.1) 0).symm
    have hpos : cumLen idx.1 + p < F.length := by
      rw [hsplit, List.length_append, List.length_append, hlen_pre]; omega
    refine ⟨hpos, ?_⟩
    conv_lhs => simp only [hsplit]
    rw [List.getElem_append_left (by rw [List.length_append, hlen_pre]; omega),
      List.getElem_append_right (by rw [hlen_pre]; omega)]
    congr 1; omega
  -- Identify the first `Mtot m` nonempty slots of `E'`: they are at positions `cumLen (idx.1 + 1) - 1`!
  have hE'_pre : ∀ (t : Fin n) (ht : t.1 < n1),
      E' t = E (F[t.1]'ht) := by
    intro t ht
    unfold E' reorderE reorderPerm
    dsimp only [Equiv.ofBijective_apply]
    unfold reorderList
    have ht' : t.1 < ((List.finRange (Mtot m)).flatMap (freshSlots code.σ E)).length := ht
    congr 1; exact List.getElem_append_left ht'
  -- Every `t < n1` belongs to a unique block `idx` with `cumLen idx.1 ≤ t < cumLen (idx.1 + 1)`.
  have hblock_of : ∀ (t : ℕ) (ht : t < n1),
      ∃ idx : Fin (Mtot m), cumLen idx.1 ≤ t ∧ t < cumLen (idx.1 + 1) := by
    intro t ht
    -- Induction on `k` from `Mtot m` downwards via `Nat.find`!
    have hex : ∃ k : ℕ, t < cumLen (k + 1) := ⟨Mtot m - 1, by
      have hMpos : 0 < Mtot m := by
        by_contra h0; have hMz : Mtot m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hMz] at hcum_end; dsimp only [cumLen] at hcum_end; simp at hcum_end; omega
      have : Mtot m - 1 + 1 = Mtot m := by omega
      rw [this, hcum_end]; exact ht⟩
    let k := Nat.find hex
    have hk_lt : t < cumLen (k + 1) := Nat.find_spec hex
    have hk_bound : k < Mtot m := by
      by_contra hge
      have hMpos : 0 < Mtot m := by
        by_contra h0; have hMz : Mtot m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hMz] at hcum_end; dsimp only [cumLen] at hcum_end; simp at hcum_end; omega
      have hle : Mtot m - 1 < k := by omega
      have := Nat.find_min hex hle
      have hEq : Mtot m - 1 + 1 = Mtot m := by omega
      rw [hEq, hcum_end] at this; exact this ht
    have hk_ge : cumLen k ≤ t := by
      by_cases hk0 : k = 0
      · rw [hk0]; dsimp only [cumLen]; simp
      · have hmin := Nat.find_min hex (show k - 1 < k by omega)
        have hEq : k - 1 + 1 = k := by omega
        rw [hEq] at hmin; exact Nat.le_of_not_lt hmin
    exact ⟨⟨k, hk_bound⟩, hk_ge, hk_lt⟩
  -- Therefore, for `t : Fin n` with `t.1 < n1`, `(E' t).Nonempty ↔ ∃ idx, t.1 = cumLen (idx.1 + 1) - 1`!
  have hne_pre_iff : ∀ (t : Fin n) (ht : t.1 < n1),
      (E' t).Nonempty ↔ ∃ idx : Fin (Mtot m), t.1 = cumLen (idx.1 + 1) - 1 := by
    intro t ht
    obtain ⟨idx, hlo, hhi⟩ := hblock_of t.1 ht
    have hstep := hcum_step' idx
    have hp : t.1 - cumLen idx.1 < (freshSlots code.σ E idx).length := by omega
    obtain ⟨hpos, hF⟩ := hF_get idx (t.1 - cumLen idx.1) hp
    have hEq_t : cumLen idx.1 + (t.1 - cumLen idx.1) = t.1 := by omega
    rw [hE'_pre t ht]
    have hF' : F[t.1]'ht = (freshSlots code.σ E idx)[t.1 - cumLen idx.1]'hp := by
      simpa [hEq_t] using hF
    rw [hF', (hlast_ne idx).2 _ hp]
    constructor
    · intro h1; exact ⟨idx, by omega⟩
    · rintro ⟨idx', h2⟩
      have hidx_eq : idx' = idx := by
        by_contra hne_i
        rcases lt_or_gt_of_ne (fun h => hne_i (Fin.ext h)) with hlt | hgt
        · have hle := hmono (idx'.1 + 1) idx.1 (by omega) (le_of_lt idx.2)
          have hpos_i := (hlast_ne idx').1
          have hst_i := hcum_step' idx'
          omega
        · have hle := hmono (idx.1 + 1) idx'.1 (by omega) (le_of_lt idx'.2)
          have hpos_i := (hlast_ne idx').1
          have hst_i := hcum_step' idx'
          omega
      subst hidx_eq; omega
  -- Hence the first `Mtot m` nonempty slots of `E'` are `⟨cumLen (idx.1 + 1) - 1, _⟩` for `idx : Fin (Mtot m)`!
  have hslots_pre :
      (nonemptySlots (fun i : Fin n1 => E' ⟨i.1, lt_of_lt_of_le i.2 hn1_le⟩)) =
      (List.finRange (Mtot m)).map (fun idx =>
        ⟨cumLen (idx.1 + 1) - 1, by
          have hle := hmono (idx.1 + 1) (Mtot m) idx.2 le_rfl
          have hpos_i := (hlast_ne idx).1
          have hst_i := hcum_step' idx
          omega⟩) := by
    have hsorted1 : (nonemptySlots (fun i : Fin n1 => E' ⟨i.1, lt_of_lt_of_le i.2 hn1_le⟩)).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange n1).filter _
    have hsorted2 : ((List.finRange (Mtot m)).map (fun idx : Fin (Mtot m) =>
        (⟨cumLen (idx.1 + 1) - 1, by
          have hle := hmono (idx.1 + 1) (Mtot m) idx.2 le_rfl
          have hpos_i := (hlast_ne idx).1; have hst_i := hcum_step' idx; omega⟩ : Fin n1))).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange (Mtot m)).imp fun {a b} hab => ?_
      change cumLen (a.1 + 1) - 1 < cumLen (b.1 + 1) - 1
      have hle := hmono (a.1 + 1) b.1 (by exact hab) (le_of_lt b.2)
      have hpos_a := (hlast_ne a).1; have hst_a := hcum_step' a
      have hpos_b := (hlast_ne b).1; have hst_b := hcum_step' b
      omega
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hsorted1 hsorted2 ?_
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n1).filter _) (hsorted2.imp ne_of_lt)).mpr fun t => ?_
    simp only [nonemptySlots, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
    rw [hne_pre_iff ⟨t.1, lt_of_lt_of_le t.2 hn1_le⟩ t.2]
    constructor
    · rintro ⟨idx, hEq⟩; exact ⟨idx, Fin.ext hEq.symm⟩
    · rintro ⟨idx, hEq⟩; exact ⟨idx, (congrArg Fin.val hEq).symm⟩
  -- Now `E' = concatE hn1_le hpre Esuf` where `hpre` is a valid Phase-1 prefix!
  let hpre : Fin n1 → Finset (Fin 4) := fun i => E' ⟨i.1, lt_of_lt_of_le i.2 hn1_le⟩
  let Esuf : Fin (n - n1) → Finset (Fin 4) := fun j => E' ⟨n1 + j.1, by omega⟩
  have hE'_concat : E' = concatE hn1_le hpre Esuf := by
    funext t; unfold concatE hpre Esuf; split_ifs with ht
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  have hhpre : isPhase1Prefix (Mtot m) hpre := by
    refine ⟨by rw [hslots_pre, List.length_map, List.length_finRange], ?_, ?_⟩
    · intro hM0; rw [← hcum_end, hM0]; dsimp only [cumLen]; simp
    · intro hMp
      have hst := hcum_step (Mtot m - 1) (by omega)
      have hpos_last := (hlast_ne ⟨Mtot m - 1, by omega⟩).1
      have hEqM : Mtot m - 1 + 1 = Mtot m := by omega
      have hn1_pos : 0 < n1 := by rw [← hcum_end, ← hEqM, hst]; omega
      refine ⟨hn1_pos, ?_⟩
      dsimp only [hpre]
      rw [hne_pre_iff ⟨n1 - 1, by omega⟩ (Nat.sub_lt hn1_pos Nat.one_pos)]
      exact ⟨⟨Mtot m - 1, by omega⟩, by dsimp only; rw [hEqM, hcum_end]⟩
  have hdone : phase1Done (Mtot m) E' := by
    rw [hE'_concat]; exact phase1Done_concatE hn1_le hhpre Esuf
  have hlen : phase1Len (Mtot m) E' = n1 := by
    rw [hE'_concat]; exact phase1Len_concatE hn1_le hhpre Esuf
  refine ⟨hdone, hlen, ?_, ?_⟩
  · -- Show `phase1Runs (Mtot m) (extractPrefix (Mtot m) E').2 idx = (freshSlots code.σ E idx).map E`.
    intro idx
    have hextr : (extractPrefix (Mtot m) E') = ⟨⟨n1, Nat.lt_succ_of_le hn1_le⟩, hpre⟩ := by
      unfold extractPrefix
      refine Sigma.ext (Fin.ext hlen) ?_
      refine Function.hfunext (congrArg Fin hlen) fun i₁ i₂ hi => ?_
      have hval : i₁.1 = i₂.1 := (Fin.heq_ext_iff hlen).mp hi
      exact heq_of_eq (by dsimp only [hpre]; congr 1; exact Fin.ext hval)
    -- Transport via `hextr`:
    have hrun_eq : phase1Runs (Mtot m) (extractPrefix (Mtot m) E').2 idx = phase1Runs (Mtot m) hpre idx := by
      have : ∀ (p : PrefixPair n), p = ⟨⟨n1, Nat.lt_succ_of_le hn1_le⟩, hpre⟩ →
          phase1Runs (Mtot m) p.2 idx = phase1Runs (Mtot m) hpre idx := by
        rintro _ rfl; rfl
      exact this _ hextr
    rw [hrun_eq]
    unfold phase1Runs
    have hlen_slots : (nonemptySlots hpre).length = Mtot m := hhpre.1
    have hi : idx.1 < (nonemptySlots hpre).length := by rw [hlen_slots]; exact idx.2
    rw [dif_pos hi]
    have hstop : ((nonemptySlots hpre)[idx.1]'hi).1 + 1 = cumLen (idx.1 + 1) := by
      dsimp only [hpre]
      simp only [hslots_pre, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have hst := hcum_step' idx; have hpos_i := (hlast_ne idx).1; omega
    have hstart : (if h0 : idx.1 = 0 then 0 else ((nonemptySlots hpre)[idx.1 - 1]'(by omega)).1 + 1) =
        cumLen idx.1 := by
      split_ifs with h0
      · rw [h0]; dsimp only [cumLen]; simp
      · dsimp only [hpre]
        simp only [hslots_pre, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        have hEq : idx.1 - 1 + 1 = idx.1 := by omega
        have hst := hcum_step (idx.1 - 1) (by omega)
        have hpos_p := (hlast_ne ⟨idx.1 - 1, by omega⟩).1
        rw [hEq] at hst ⊢; omega
    rw [hstop, hstart]
    -- The `filterMap` over `Fin n1` of `cumLen idx.1 ≤ t < cumLen (idx.1 + 1)` is `(freshSlots code.σ E idx).map E`!
    have hst := hcum_step' idx
    have hfilt : (List.finRange n1).filterMap (fun t =>
        if cumLen idx.1 ≤ t.1 ∧ t.1 < cumLen (idx.1 + 1) then some (hpre t) else none) =
        (List.finRange (freshSlots code.σ E idx).length).map (fun p =>
          hpre ⟨cumLen idx.1 + p.1, by
            have := hmono (idx.1 + 1) (Mtot m) idx.2 le_rfl; omega⟩) := by
      have hfm : ∀ (L : List (Fin n1)),
          L.filterMap (fun t => if cumLen idx.1 ≤ t.1 ∧ t.1 < cumLen (idx.1 + 1) then some (hpre t) else none) =
          (L.filter (fun t => decide (cumLen idx.1 ≤ t.1 ∧ t.1 < cumLen (idx.1 + 1)))).map hpre := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases hx : cumLen idx.1 ≤ x.1 ∧ x.1 < cumLen (idx.1 + 1)
          · simp [hx, ih]
          · simp [hx, ih]
      rw [hfm]
      have hfl : (List.finRange n1).filter (fun t => decide (cumLen idx.1 ≤ t.1 ∧ t.1 < cumLen (idx.1 + 1))) =
          (List.finRange (freshSlots code.σ E idx).length).map (fun p =>
            ⟨cumLen idx.1 + p.1, by
              have := hmono (idx.1 + 1) (Mtot m) idx.2 le_rfl; omega⟩) := by
        have hs1 : ((List.finRange n1).filter (fun t => decide (cumLen idx.1 ≤ t.1 ∧ t.1 < cumLen (idx.1 + 1)))).Pairwise (· < ·) :=
          (List.pairwise_lt_finRange n1).filter _
        have hs2 : ((List.finRange (freshSlots code.σ E idx).length).map (fun p : Fin (freshSlots code.σ E idx).length =>
            (⟨cumLen idx.1 + p.1, by
              have := hmono (idx.1 + 1) (Mtot m) idx.2 le_rfl; omega⟩ : Fin n1))).Pairwise (· < ·) := by
          rw [List.pairwise_map]
          exact (List.pairwise_lt_finRange _).imp fun {a b} hab => by
            change cumLen idx.1 + a.1 < cumLen idx.1 + b.1; exact Nat.add_lt_add_left hab _
        refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hs1 hs2 ?_
        refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n1).filter _) (hs2.imp ne_of_lt)).mpr fun t => ?_
        rw [List.mem_filter, List.mem_map]
        simp only [List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨hlo, hhi⟩; exact ⟨⟨t.1 - cumLen idx.1, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨p, rfl⟩; dsimp only; exact ⟨by omega, by omega⟩
      rw [hfl, List.map_map]; rfl
    rw [hfilt]
    refine List.ext_getElem (by simp) fun p hp1 hp2 => ?_
    rw [List.getElem_map, List.getElem_finRange, List.getElem_map]
    dsimp only [hpre]
    simp only [Fin.val_cast]
    have hp_lt : p < (freshSlots code.σ E idx).length := by simpa using hp2
    have hlt_n1 : cumLen idx.1 + p < n1 := by
      have := hmono (idx.1 + 1) (Mtot m) idx.2 le_rfl; omega
    rw [hE'_pre ⟨cumLen idx.1 + p, lt_of_lt_of_le hlt_n1 hn1_le⟩ hlt_n1]
    obtain ⟨hpos, hF⟩ := hF_get idx p hp_lt
    congr 1
  · -- Show `List.ofFn (extractSuffix (Mtot m) E') = (codedSlots code.σ E).map E`.
    have hclen : (codedSlots code.σ E).length = n - n1 := by
      have := reorderList_length code.σ E
      unfold reorderList at this; rw [List.length_append] at this; dsimp only [n1, F]; omega
    have hlen' : phase1Len (Mtot m) (reorderE code.σ E) = n1 := hlen
    refine List.ext_getElem (by simp [hclen, hlen']) fun p hp1 hp2 => ?_
    rw [List.getElem_ofFn, List.getElem_map]
    unfold extractSuffix
    change E ((reorderList code.σ E)[phase1Len (Mtot m) E' + p]'_) = E ((codedSlots code.σ E)[p]'_)
    have hge : ((List.finRange (Mtot m)).flatMap (freshSlots code.σ E)).length ≤ phase1Len (Mtot m) E' + p := by
      change n1 ≤ phase1Len (Mtot m) E' + p; omega
    congr 1
    conv_lhs => arg 1; unfold reorderList
    rw [List.getElem_append_right hge]
    congr 1; change phase1Len (Mtot m) E' + p - n1 = p; omega

/-- On `allReleased code.σ E`, running `simState` on the Phase-1 runs and coded suffix of
`reorderE code.σ E` recovers `E` exactly! -/
lemma simState_reorderE {Fq : Type*} {n : ℕ} {m : Fin 4 → ℕ}
    (code : UncodedFirstCode Fq n m) (E : Fin n → Finset (Fin 4))
    (hrel : allReleased code.σ E) :
    ∀ (k : ℕ) (hk : k ≤ n) (coded : List (Finset (Fin 4)))
      (hcoded : ∀ s (hs : s < (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ slotTag code.σ E t = none)).card),
        coded.getD s ∅ = E ((codedSlots code.σ E)[s]'(by
          have hle : (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ slotTag code.σ E t = none)).card ≤
              (codedSlots code.σ E).length := by
            have hcard : (codedSlots code.σ E).length = (codedSlots code.σ E).toFinset.card :=
              (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm
            rw [hcard]
            refine Finset.card_le_card fun t ht => ?_
            rw [Finset.mem_filter] at ht
            simp [codedSlots, ht.2.2]
          omega))),
      let st := simState code.σ (fun idx => (freshSlots code.σ E idx).map E) coded k hk
      (∀ i : Fin k, st.1 i = E ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ∧
      (∀ idx : Fin (Mtot m), st.2.1 idx =
        (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ slotTag code.σ E t = some idx)).card) ∧
      (st.2.2.1 = (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ slotTag code.σ E t = none)).card) ∧
      (∀ i : Fin k, st.2.2.2 i =
        if slotTag code.σ E ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = none then
          some (Finset.univ.filter (fun t : Fin n => t.1 < i.1 ∧ slotTag code.σ E t = none)).card
        else none) := by
  intro k
  induction k with
  | zero =>
    intro hk coded _
    refine ⟨fun i => Fin.elim0 i, fun idx => ?_, ?_, fun i => Fin.elim0 i⟩
    · simp [simState]
    · simp [simState]
  | succ k ih =>
    intro hk coded hcoded
    have hcoded_k : ∀ s (hs : s < (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ slotTag code.σ E t = none)).card),
        coded.getD s ∅ = E ((codedSlots code.σ E)[s]'(by
          have hcard : (codedSlots code.σ E).length = (codedSlots code.σ E).toFinset.card :=
            (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm
          have hle : (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ slotTag code.σ E t = none)).card ≤
              (codedSlots code.σ E).length := by
            rw [hcard]; refine Finset.card_le_card fun t ht => ?_
            rw [Finset.mem_filter] at ht; simp [codedSlots, ht.2.2]
          omega)) := fun s hs => hcoded s (lt_of_lt_of_le hs (Finset.card_le_card fun t ht => by
            rw [Finset.mem_filter] at ht ⊢; exact ⟨Finset.mem_univ _, Nat.lt_succ_of_lt ht.2.1, ht.2.2⟩))
    obtain ⟨hEpre, huF, huC, hcPos⟩ := ih (Nat.le_of_succ_le hk) coded hcoded_k
    -- `Epre` equals `fun i => E ⟨i.1, lt_trans i.2 hk⟩`, so `σ ⟨k, hk⟩ Epre = slotTag code.σ E ⟨k, hk⟩`!
    have hEpre_eq : (simState code.σ (fun idx => (freshSlots code.σ E idx).map E) coded k (Nat.le_of_succ_le hk)).1 =
        fun i : Fin k => E ⟨i.1, lt_trans i.2 hk⟩ := funext hEpre
    have htag : code.σ ⟨k, hk⟩ (simState code.σ (fun idx => (freshSlots code.σ E idx).map E) coded k (Nat.le_of_succ_le hk)).1 =
        slotTag code.σ E ⟨k, hk⟩ := by
      rw [hEpre_eq]; rfl
    -- Helper: index of `⟨k, hk⟩` in a filtered `List.finRange n` equals the count of elements `< k`!
    have hfilt_idx : ∀ (P : Fin n → Prop) [DecidablePred P] (hPk : P ⟨k, hk⟩),
        ∃ hlt : (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ P t)).card <
            ((List.finRange n).filter (fun t => decide (P t))).length,
          ((List.finRange n).filter (fun t => decide (P t)))[(Finset.univ.filter (fun t : Fin n => t.1 < k ∧ P t)).card]'hlt = ⟨k, hk⟩ := by
      intro P _ hPk
      let L := (List.finRange n).filter (fun t => decide (P t))
      have hmem : (⟨k, hk⟩ : Fin n) ∈ L := by
        dsimp only [L]; rw [List.mem_filter]; exact ⟨List.mem_finRange _, decide_eq_true hPk⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
      have hsorted : L.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
      have hnd : L.Nodup := (List.nodup_finRange n).filter _
      have hidx_eq_card : idx = (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ P t)).card := by
        conv_lhs => rw [← Fintype.card_fin idx, ← Finset.card_univ]
        refine Finset.card_bij (fun (i : Fin idx) _ => L[i.1]'(lt_trans i.2 hidx_lt)) ?_ ?_ ?_
        · intro i _
          rw [Finset.mem_filter]
          have hlt := List.pairwise_iff_getElem.mp hsorted i.1 idx (lt_trans i.2 hidx_lt) hidx_lt i.2
          rw [hidx_eq] at hlt
          have hmi : L[i.1]'(lt_trans i.2 hidx_lt) ∈ L := List.getElem_mem _
          dsimp only [L] at hmi; rw [List.mem_filter] at hmi
          exact ⟨Finset.mem_univ _, hlt, of_decide_eq_true hmi.2⟩
        · intro i₁ _ i₂ _ hEq; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
        · intro t ht
          rw [Finset.mem_filter] at ht
          have hmt : t ∈ L := by
            dsimp only [L]; rw [List.mem_filter]; exact ⟨List.mem_finRange t, decide_eq_true ht.2.2⟩
          obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmt
          have hj_lt_idx : j < idx := by
            by_contra hge
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt_ji
            · rw [hidx_eq] at hj_eq; exact lt_irrefl _ (hj_eq ▸ ht.2.1)
            · have := List.pairwise_iff_getElem.mp hsorted idx j hidx_lt hj_lt hlt_ji
              rw [hidx_eq, hj_eq] at this; exact absurd ht.2.1 (not_lt.mpr (le_of_lt this))
          exact ⟨⟨j, hj_lt_idx⟩, Finset.mem_univ _, hj_eq⟩
      subst hidx_eq_card
      exact ⟨hidx_lt, hidx_eq⟩
    unfold simState; dsimp only
    rw [htag]
    cases hst : slotTag code.σ E ⟨k, hk⟩ with
    | some idx =>
      dsimp only
      obtain ⟨hlt_f, hget_f⟩ := hfilt_idx (fun t => slotTag code.σ E t = some idx) hst
      have hpat : ((freshSlots code.σ E idx).map E).getD
          ((simState code.σ (fun idx => (freshSlots code.σ E idx).map E) coded k (Nat.le_of_succ_le hk)).2.1 idx) ∅ =
          E ⟨k, hk⟩ := by
        rw [huF idx]
        have hlt_m : (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ slotTag code.σ E t = some idx)).card <
            ((freshSlots code.σ E idx).map E).length := by
          rw [List.length_map]; exact hlt_f
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some, List.getElem_map]
        unfold freshSlots; rw [hget_f]
      refine ⟨fun i => ?_, fun idx' => ?_, ?_, fun i => ?_⟩
      · split_ifs with hi
        · exact hEpre ⟨i.1, hi⟩
        · have hik : i.1 = k := by omega
          rw [hpat]; congr 1; exact Fin.ext hik.symm
      · by_cases hidx' : idx' = idx
        · rcases hidx' with rfl
          rw [Function.update_self, huF idx']
          have hset : Finset.univ.filter (fun t : Fin n => t.1 < k + 1 ∧ slotTag code.σ E t = some idx') =
              insert ⟨k, hk⟩ (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ slotTag code.σ E t = some idx')) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.ext_iff]
            constructor
            · rintro ⟨hlt, htag'⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
              · right; exact ⟨h1, htag'⟩
              · left; exact h2
            · rintro (hEq | ⟨h1, h2⟩)
              · have ht : t = ⟨k, hk⟩ := Fin.ext hEq
                exact ⟨by omega, by rw [ht]; exact hst⟩
              · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
          rw [hset, Finset.card_insert_of_notMem (by simp [Finset.mem_filter])]
        · rw [Function.update_of_ne hidx', huF idx']
          congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
          · intro ⟨h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | hEq
            · exact ⟨hlt, h2⟩
            · have ht : t = ⟨k, hk⟩ := Fin.ext hEq
              rw [ht, hst] at h2; exact absurd (Option.some.inj h2).symm hidx'
      · rw [huC]
        congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        · intro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | hEq
          · exact ⟨hlt, h2⟩
          · have ht : t = ⟨k, hk⟩ := Fin.ext hEq
            simp [ht, hst] at h2
      · by_cases hi : i.1 < k
        · simp only [hi, dite_true]; exact hcPos ⟨i.1, hi⟩
        · simp only [hi, dite_false]
          have hik : i.1 = k := by omega
          have heq_i : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext hik
          rw [heq_i, hst]; simp
    | none =>
      dsimp only
      obtain ⟨hlt_c, hget_c⟩ := hfilt_idx (fun t => slotTag code.σ E t = none) hst
      have hset_c : Finset.univ.filter (fun t : Fin n => t.1 < k + 1 ∧ slotTag code.σ E t = none) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ slotTag code.σ E t = none)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, htag'⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
          · right; exact ⟨h1, htag'⟩
          · left; exact h2
        · rintro (hEq | ⟨h1, h2⟩)
          · have ht : t = ⟨k, hk⟩ := Fin.ext hEq
            exact ⟨by omega, by rw [ht]; exact hst⟩
          · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      have hcard_succ : (Finset.univ.filter (fun t : Fin n => t.1 < k + 1 ∧ slotTag code.σ E t = none)).card =
          (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ slotTag code.σ E t = none)).card + 1 := by
        rw [hset_c, Finset.card_insert_of_notMem (by simp [Finset.mem_filter])]
      have hpat : coded.getD
          (simState code.σ (fun idx => (freshSlots code.σ E idx).map E) coded k (Nat.le_of_succ_le hk)).2.2.1 ∅ =
          E ⟨k, hk⟩ := by
        rw [huC]
        have hs : (Finset.univ.filter (fun t : Fin n => t.1 < k ∧ slotTag code.σ E t = none)).card <
            (Finset.univ.filter (fun t : Fin n => t.1 < k + 1 ∧ slotTag code.σ E t = none)).card := by omega
        rw [hcoded _ hs]; unfold codedSlots; rw [hget_c]
      refine ⟨fun i => ?_, fun idx' => ?_, ?_, fun i => ?_⟩
      · split_ifs with hi
        · exact hEpre ⟨i.1, hi⟩
        · have hik : i.1 = k := by omega
          rw [hpat]; congr 1; exact Fin.ext hik.symm
      · rw [huF idx']
        congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        · intro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | hEq
          · exact ⟨hlt, h2⟩
          · have ht : t = ⟨k, hk⟩ := Fin.ext hEq
            simp [ht, hst] at h2
      · rw [huC, hcard_succ]
      · by_cases hi : i.1 < k
        · simp only [hi, dite_true]; exact hcPos ⟨i.1, hi⟩
        · simp only [hi, dite_false]
          have hik : i.1 = k := by omega
          have heq_i : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext hik
          rw [heq_i, hst, if_pos rfl, huC, hik]

/-- Corollary: `reorderE code.σ` is injective on `{E | allReleased code.σ E}`! -/
lemma reorderE_injOn_allReleased {Fq : Type*} {n : ℕ} {m : Fin 4 → ℕ}
    (code : UncodedFirstCode Fq n m) {E₁ E₂ : Fin n → Finset (Fin 4)}
    (h1 : allReleased code.σ E₁) (h2 : allReleased code.σ E₂)
    (hEq : reorderE code.σ E₁ = reorderE code.σ E₂) :
    E₁ = E₂ := by
  obtain ⟨_, _, hruns1, hsuf1⟩ := reorderE_phase1_props code E₁ h1
  obtain ⟨_, _, hruns2, hsuf2⟩ := reorderE_phase1_props code E₂ h2
  have hruns_eq : (fun idx => (freshSlots code.σ E₁ idx).map E₁) =
      (fun idx => (freshSlots code.σ E₂ idx).map E₂) := by
    funext idx; rw [← hruns1 idx, ← hruns2 idx, hEq]
  have hsuf_eq : (codedSlots code.σ E₁).map E₁ = (codedSlots code.σ E₂).map E₂ := by
    rw [← hsuf1, ← hsuf2, hEq]
  have hsim1 := (simState_reorderE code E₁ h1 n le_rfl ((codedSlots code.σ E₁).map E₁) (fun s hs => by
    have hle : (Finset.univ.filter (fun t : Fin n => t.1 < n ∧ slotTag code.σ E₁ t = none)).card ≤
        (codedSlots code.σ E₁).length := by
      have hcard : (codedSlots code.σ E₁).length = (codedSlots code.σ E₁).toFinset.card :=
        (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm
      rw [hcard]; refine Finset.card_le_card fun t ht => by
        rw [Finset.mem_filter] at ht; simp [codedSlots, ht.2.2]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; omega), Option.getD_some, List.getElem_map])).1
  have hsim2 := (simState_reorderE code E₂ h2 n le_rfl ((codedSlots code.σ E₂).map E₂) (fun s hs => by
    have hle : (Finset.univ.filter (fun t : Fin n => t.1 < n ∧ slotTag code.σ E₂ t = none)).card ≤
        (codedSlots code.σ E₂).length := by
      have hcard : (codedSlots code.σ E₂).length = (codedSlots code.σ E₂).toFinset.card :=
        (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm
      rw [hcard]; refine Finset.card_le_card fun t ht => by
        rw [Finset.mem_filter] at ht; simp [codedSlots, ht.2.2]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; omega), Option.getD_some, List.getElem_map])).1
  funext i
  rw [← hsim1 i, ← hsim2 i, hruns_eq, hsuf_eq]

/-- Construct the length-`n` reordered `TwoPhaseCode` from an `UncodedFirstCode` of length `n`. -/
noncomputable def reorderToTwoPhase {Fq : Type*} [Nonempty Fq] {n : ℕ} {m : Fin 4 → ℕ}
    (code : UncodedFirstCode Fq n m) : TwoPhaseCode Fq n m where
  enc2 := fun n1 h t M E2pre =>
    -- Run `simState` on `(phase1Runs (Mtot m) h, List.ofFn E2pre)` to find the `t`-th coded slot!
    let runs := phase1Runs (Mtot m) h
    let coded := List.ofFn E2pre
    let st := simState code.σ runs coded n le_rfl
    -- Find the first slot `s : Fin n` with `st.2.2.2 s = some t.1`!
    if hex : ∃ s : Fin n, st.2.2.2 s = some t.1 then
      let s := Classical.choose hex
      code.encStar s M (fun i => st.1 ⟨i.1, lt_trans i.2 s.2⟩)
    else Classical.arbitrary Fq
  dec0 := fun y E' =>
    let runs := phase1Runs (Mtot m) (extractPrefix (Mtot m) E').2
    let coded := List.ofFn (extractSuffix (Mtot m) E')
    let st := simState code.σ runs coded n le_rfl
    let n1 := phase1Len (Mtot m) E'
    let ySim : Fin n → Option Fq := fun s =>
      match code.σ s (fun i => st.1 ⟨i.1, lt_trans i.2 s.2⟩) with
      | some idx =>
        let slots := nonemptySlots E'
        if hi : idx.1 < slots.length then
          if (0 : Fin 4) ∈ st.1 s then y (slots[idx.1]'hi) else none
        else none
      | none =>
        match st.2.2.2 s with
        | some c => if hc : n1 + c < n then y ⟨n1 + c, hc⟩ else none
        | none => none
    code.dec0 ySim st.1
  dec1 := fun y E' =>
    let runs := phase1Runs (Mtot m) (extractPrefix (Mtot m) E').2
    let coded := List.ofFn (extractSuffix (Mtot m) E')
    let st := simState code.σ runs coded n le_rfl
    let n1 := phase1Len (Mtot m) E'
    let ySim : Fin n → Option Fq := fun s =>
      match code.σ s (fun i => st.1 ⟨i.1, lt_trans i.2 s.2⟩) with
      | some idx =>
        let slots := nonemptySlots E'
        if hi : idx.1 < slots.length then
          if (1 : Fin 4) ∈ st.1 s then y (slots[idx.1]'hi) else none
        else none
      | none =>
        match st.2.2.2 s with
        | some c => if hc : n1 + c < n then y ⟨n1 + c, hc⟩ else none
        | none => none
    code.dec1 ySim st.1
  dec2 := fun y E' =>
    let runs := phase1Runs (Mtot m) (extractPrefix (Mtot m) E').2
    let coded := List.ofFn (extractSuffix (Mtot m) E')
    let st := simState code.σ runs coded n le_rfl
    let n1 := phase1Len (Mtot m) E'
    let ySim : Fin n → Option Fq := fun s =>
      match code.σ s (fun i => st.1 ⟨i.1, lt_trans i.2 s.2⟩) with
      | some idx =>
        let slots := nonemptySlots E'
        if hi : idx.1 < slots.length then
          if (2 : Fin 4) ∈ st.1 s then y (slots[idx.1]'hi) else none
        else none
      | none =>
        match st.2.2.2 s with
        | some c => if hc : n1 + c < n then y ⟨n1 + c, hc⟩ else none
        | none => none
    code.dec2 ySim st.1
  dec3 := fun y E' =>
    let runs := phase1Runs (Mtot m) (extractPrefix (Mtot m) E').2
    let coded := List.ofFn (extractSuffix (Mtot m) E')
    let st := simState code.σ runs coded n le_rfl
    let n1 := phase1Len (Mtot m) E'
    let ySim : Fin n → Option Fq := fun s =>
      match code.σ s (fun i => st.1 ⟨i.1, lt_trans i.2 s.2⟩) with
      | some idx =>
        let slots := nonemptySlots E'
        if hi : idx.1 < slots.length then
          if (3 : Fin 4) ∈ st.1 s then y (slots[idx.1]'hi) else none
        else none
      | none =>
        match st.2.2.2 s with
        | some c => if hc : n1 + c < n then y ⟨n1 + c, hc⟩ else none
        | none => none
    code.dec3 ySim st.1

/-- On `E' = reorderE code.σ E` with `allReleased code.σ E`, the reordered two-phase code's
decoded outputs agree with `code.dec_k` on `(M, E)` for every receiver `k` and every message `M`! -/
lemma reorderToTwoPhase_sim_eq {Fq : Type*} [Nonempty Fq] {n : ℕ} {m : Fin 4 → ℕ}
    (code : UncodedFirstCode Fq n m) (M : Msg4 Fq m) (E : Fin n → Finset (Fin 4))
    (hrel : allReleased code.σ E) :
    let tp := reorderToTwoPhase code
    let E' := reorderE code.σ E
    tp.dec0 (twoPhaseObs tp 0 M E') E' = code.dec0 (ufObs code 0 M E) E ∧
    tp.dec1 (twoPhaseObs tp 1 M E') E' = code.dec1 (ufObs code 1 M E) E ∧
    tp.dec2 (twoPhaseObs tp 2 M E') E' = code.dec2 (ufObs code 2 M E) E ∧
    tp.dec3 (twoPhaseObs tp 3 M E') E' = code.dec3 (ufObs code 3 M E) E := by
  classical
  dsimp only
  let tp := reorderToTwoPhase code
  let E' := reorderE code.σ E
  obtain ⟨hdone, hlen, hruns, hsuf⟩ := reorderE_phase1_props code E hrel
  have hruns_fn : phase1Runs (Mtot m) (extractPrefix (Mtot m) E').2 =
      fun idx => (freshSlots code.σ E idx).map E := funext hruns
  have hsim := simState_reorderE code E hrel n le_rfl ((codedSlots code.σ E).map E) (fun s hs => by
    have hle : (Finset.univ.filter (fun t : Fin n => t.1 < n ∧ slotTag code.σ E t = none)).card ≤
        (codedSlots code.σ E).length := by
      have hcard : (codedSlots code.σ E).length = (codedSlots code.σ E).toFinset.card :=
        (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm
      rw [hcard]; refine Finset.card_le_card fun t ht => by
        rw [Finset.mem_filter] at ht; simp [codedSlots, ht.2.2]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; omega), Option.getD_some, List.getElem_map])
  have hst1 : (simState code.σ (fun idx => (freshSlots code.σ E idx).map E) ((codedSlots code.σ E).map E) n le_rfl).1 = E :=
    funext hsim.1
  -- Show for any receiver `k`, the reconstructed `ySim` equals `ufObs code k M E`!
  have hySim_eq : ∀ k : Fin 4,
      (fun s : Fin n =>
        match code.σ s (fun i => E ⟨i.1, lt_trans i.2 s.2⟩) with
        | some idx =>
          if hi : idx.1 < (nonemptySlots E').length then
            if k ∈ E s then twoPhaseObs tp k M E' ((nonemptySlots E')[idx.1]'hi) else none
          else none
        | none =>
          match (simState code.σ (fun idx => (freshSlots code.σ E idx).map E) ((codedSlots code.σ E).map E) n le_rfl).2.2.2 s with
          | some c => if hc : phase1Len (Mtot m) E' + c < n then twoPhaseObs tp k M E' ⟨phase1Len (Mtot m) E' + c, hc⟩ else none
          | none => none) =
      ufObs code k M E := by
    intro k
    funext s
    unfold ufObs ufTx
    cases hσ : code.σ s (fun i => E ⟨i.1, lt_trans i.2 s.2⟩) with
    | some idx =>
      have hi : idx.1 < (nonemptySlots E').length := lt_of_lt_of_le idx.2 hdone
      simp only [hi, dite_true]
      split_ifs with hk
      · -- `k ∈ E s` and `slotTag code.σ E s = some idx`, so `s` IS the release slot of `idx`!
        unfold twoPhaseObs
        have hslot_E : E' ((nonemptySlots E')[idx.1]'hi) = E s := by
          -- `firstRecVec` at `idx` is the unique nonempty element of `phase1Runs idx = (freshSlots idx).map E`!
          have hmem_s : s ∈ freshSlots code.σ E idx := by
            unfold freshSlots; rw [List.mem_filter]; exact ⟨List.mem_finRange s, decide_eq_true hσ⟩
          obtain ⟨t_rel, hmem_r, hne_r, hzero_r, _⟩ := freshSlots_release_structure code E hrel idx
          have hs_eq : s = t_rel := by
            by_contra hne_s
            have hz := hzero_r s hmem_s hne_s
            rw [hz] at hk; exact absurd hk (Finset.notMem_empty k)
          subst hs_eq
          -- `E' ((nonemptySlots E')[idx])` is the last element of `phase1Runs idx`, which is `E s`!
          have hne_slot : (E' ((nonemptySlots E')[idx.1]'hi)).Nonempty := by
            have hm : (nonemptySlots E')[idx.1]'hi ∈ nonemptySlots E' := List.getElem_mem _
            unfold nonemptySlots at hm; rw [List.mem_filter] at hm; exact of_decide_eq_true hm.2
          have hmem_run : E' ((nonemptySlots E')[idx.1]'hi) ∈ (freshSlots code.σ E idx).map E := by
            rw [← hruns idx]
            -- `(nonemptySlots E')[idx]` is the last slot of `idx`'s block in `extractPrefix E'`.
            have hlt_n1 : ((nonemptySlots E')[idx.1]'hi).1 < phase1Len (Mtot m) E' := by
              have hMpos : 0 < Mtot m := lt_of_le_of_lt (Nat.zero_le _) idx.2
              unfold phase1Len; rw [dif_pos ⟨hMpos, hdone⟩]
              by_cases hlast : idx.1 = Mtot m - 1
              · have hEq_s : ((nonemptySlots E')[idx.1]'hi).1 = ((nonemptySlots E')[Mtot m - 1]'(by omega)).1 := by
                  congr 2
                omega
              · have hsorted : (nonemptySlots E').Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
                have hltM1 : Mtot m - 1 < (nonemptySlots E').length := by
                  have hd : Mtot m ≤ (nonemptySlots E').length := hdone
                  omega
                have hlt := List.pairwise_iff_getElem.mp hsorted idx.1 (Mtot m - 1) hi hltM1 (by omega)
                have : ((nonemptySlots E')[idx.1]'hi).1 < ((nonemptySlots E')[Mtot m - 1]'hltM1).1 := hlt
                omega
            unfold phase1Runs
            have hpre_eq := extractPrefix_isPhase1Prefix (Mtot m) E' hdone
            have hi_pre : idx.1 < (nonemptySlots (extractPrefix (Mtot m) E').2).length := by
              rw [hpre_eq.1]; exact idx.2
            rw [dif_pos hi_pre, List.mem_filterMap]
            refine ⟨⟨((nonemptySlots E')[idx.1]'hi).1, hlt_n1⟩, List.mem_finRange _, ?_⟩
            -- `((nonemptySlots (extractPrefix E').2)[idx]).1 = ((nonemptySlots E')[idx]).1`!
            have hget_pre : ∀ (j : ℕ) (hj : j < Mtot m),
                ((nonemptySlots (extractPrefix (Mtot m) E').2)[j]'(by rw [hpre_eq.1]; exact hj)).1 =
                ((nonemptySlots E')[j]'(lt_of_lt_of_le hj hdone)).1 := by
              intro j hj
              have hsl' : nonemptySlots E' =
                  (nonemptySlots (extractPrefix (Mtot m) E').2).map (fun t => ⟨t.1, lt_of_lt_of_le t.2 (phase1Len_le (Mtot m) E')⟩) ++
                  (nonemptySlots (extractSuffix (Mtot m) E')).map (fun t => ⟨phase1Len (Mtot m) E' + t.1, by omega⟩) := by
                conv_lhs => rw [← concatE_extract (M := Mtot m) E']
                exact nonemptySlots_concatE (phase1Len_le (Mtot m) E') (extractPrefix (Mtot m) E').2 (extractSuffix (Mtot m) E')
              have hlen_l : j < ((nonemptySlots (extractPrefix (Mtot m) E').2).map (fun t => (⟨t.1, lt_of_lt_of_le t.2 (phase1Len_le (Mtot m) E')⟩ : Fin n))).length := by
                rw [List.length_map, hpre_eq.1]; exact hj
              have heq_elem : (nonemptySlots E')[j]'(lt_of_lt_of_le hj hdone) =
                  ((nonemptySlots (extractPrefix (Mtot m) E').2).map (fun t => (⟨t.1, lt_of_lt_of_le t.2 (phase1Len_le (Mtot m) E')⟩ : Fin n)))[j]'hlen_l := by
                simp only [hsl']
                exact List.getElem_append_left hlen_l
              rw [heq_elem, List.getElem_map]
            have hstop_eq : ((nonemptySlots (extractPrefix (Mtot m) E').2)[idx.1]'hi_pre).1 + 1 =
                ((nonemptySlots E')[idx.1]'hi).1 + 1 := by rw [hget_pre idx.1 idx.2]
            have hstart_le : (if h0 : idx.1 = 0 then 0 else ((nonemptySlots (extractPrefix (Mtot m) E').2)[idx.1 - 1]'(by omega)).1 + 1) ≤
                ((nonemptySlots E')[idx.1]'hi).1 := by
              split_ifs with h0
              · exact Nat.zero_le _
              · rw [hget_pre (idx.1 - 1) (by omega)]
                have hsorted : (nonemptySlots E').Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
                have hlt := List.pairwise_iff_getElem.mp hsorted (idx.1 - 1) idx.1 (by omega) hi (by omega)
                exact hlt
            have hcond : (if h0 : idx.1 = 0 then 0 else ((nonemptySlots (extractPrefix (Mtot m) E').2)[idx.1 - 1]'(by omega)).1 + 1) ≤
                ((nonemptySlots E')[idx.1]'hi).1 ∧
                ((nonemptySlots E')[idx.1]'hi).1 < ((nonemptySlots (extractPrefix (Mtot m) E').2)[idx.1]'hi_pre).1 + 1 :=
              ⟨hstart_le, by omega⟩
            rw [if_pos hcond]; rfl
          rw [List.mem_map] at hmem_run
          rcases hmem_run with ⟨t₀, ht₀, hEt₀⟩
          by_cases ht_eq : t₀ = s
          · rw [← hEt₀, ht_eq]
          · rw [hzero_r t₀ ht₀ ht_eq] at hEt₀
            rw [← hEt₀] at hne_slot; exact absurd hne_slot Finset.not_nonempty_empty
        rw [hslot_E, if_pos hk]
        congr 1
        -- `twoPhaseTx tp M E' ((nonemptySlots E')[idx]) = pktVal m M idx`!
        have hpc : prefixNonempty E' ((nonemptySlots E')[idx.1]'hi) = idx.1 := by
          have hsorted : (nonemptySlots E').Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
          have hnd : (nonemptySlots E').Nodup := (List.nodup_finRange n).filter _
          unfold prefixNonempty
          symm
          conv_lhs => rw [← Fintype.card_fin idx.1, ← Finset.card_univ]
          refine Finset.card_bij (fun (j : Fin idx.1) _ => (nonemptySlots E')[j.1]'(lt_trans j.2 hi)) ?_ ?_ ?_
          · intro j _
            rw [Finset.mem_filter]
            have hlt := List.pairwise_iff_getElem.mp hsorted j.1 idx.1 (lt_trans j.2 hi) hi j.2
            have hm := List.getElem_mem (l := nonemptySlots E') (n := j.1) (h := lt_trans j.2 hi)
            unfold nonemptySlots at hm; rw [List.mem_filter] at hm
            exact ⟨Finset.mem_univ _, hlt, of_decide_eq_true hm.2⟩
          · intro j₁ _ j₂ _ hEq; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
          · intro t ht
            rw [Finset.mem_filter] at ht
            have hmt : t ∈ nonemptySlots E' := by
              unfold nonemptySlots; rw [List.mem_filter]; exact ⟨List.mem_finRange t, decide_eq_true ht.2.2⟩
            obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmt
            have hj_lt_idx : j < idx.1 := by
              by_contra hge
              rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt_ji
              · rw [hj_eq] at ht; exact lt_irrefl _ ht.2.1
              · have := List.pairwise_iff_getElem.mp hsorted idx.1 j hi hj_lt hlt_ji
                rw [hj_eq] at this; exact absurd ht.2.1 (not_lt.mpr (le_of_lt this))
            exact ⟨⟨j, hj_lt_idx⟩, Finset.mem_univ _, hj_eq⟩
        unfold twoPhaseTx
        have hlt_M : prefixNonempty E' ((nonemptySlots E')[idx.1]'hi) < Mtot m := by rw [hpc]; exact idx.2
        rw [dif_pos hlt_M]
        congr 1; exact Fin.ext hpc
      · rfl
    | none =>
      have hpos_s := hsim.2.2.2 s
      have htag_s : slotTag code.σ E s = none := hσ
      rw [if_pos htag_s] at hpos_s
      rw [hpos_s]
      let c := (Finset.univ.filter (fun t : Fin n => t.1 < s.1 ∧ slotTag code.σ E t = none)).card
      -- Show `s = (codedSlots code.σ E)[c]` and `phase1Len (Mtot m) E' + c < n`!
      have hc_lt_coded : c < (codedSlots code.σ E).length ∧
          (codedSlots code.σ E)[c]'(by
            have hcard : (codedSlots code.σ E).length = (codedSlots code.σ E).toFinset.card :=
              (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm
            have hsub : Finset.univ.filter (fun t : Fin n => t.1 < s.1 ∧ slotTag code.σ E t = none) ⊂
                (codedSlots code.σ E).toFinset := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun t ht => by rw [Finset.mem_filter] at ht; simp [codedSlots, ht.2.2], fun hEq => ?_⟩
              have hms : s ∈ (codedSlots code.σ E).toFinset := by simp [codedSlots, htag_s]
              rw [← hEq, Finset.mem_filter] at hms; exact lt_irrefl _ hms.2.1
            rw [hcard]; exact Finset.card_lt_card hsub) = s := by
        have hms : s ∈ codedSlots code.σ E := by
          unfold codedSlots; rw [List.mem_filter]; exact ⟨List.mem_finRange s, decide_eq_true htag_s⟩
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hms
        have hsorted : (codedSlots code.σ E).Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
        have hnd : (codedSlots code.σ E).Nodup := (List.nodup_finRange n).filter _
        have hj_eq_c : j = c := by
          conv_lhs => rw [← Fintype.card_fin j, ← Finset.card_univ]
          refine Finset.card_bij (fun (i : Fin j) _ => (codedSlots code.σ E)[i.1]'(lt_trans i.2 hj_lt)) ?_ ?_ ?_
          · intro i _
            rw [Finset.mem_filter]
            have hlt := List.pairwise_iff_getElem.mp hsorted i.1 j (lt_trans i.2 hj_lt) hj_lt i.2
            rw [hj_eq] at hlt
            have hmi := List.getElem_mem (l := codedSlots code.σ E) (n := i.1) (h := lt_trans i.2 hj_lt)
            unfold codedSlots at hmi; rw [List.mem_filter] at hmi
            exact ⟨Finset.mem_univ _, hlt, of_decide_eq_true hmi.2⟩
          · intro i₁ _ i₂ _ hEq; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
          · intro t ht
            rw [Finset.mem_filter] at ht
            have hmt : t ∈ codedSlots code.σ E := by
              unfold codedSlots; rw [List.mem_filter]; exact ⟨List.mem_finRange t, decide_eq_true ht.2.2⟩
            obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hmt
            have hi_lt_j : i < j := by
              by_contra hge
              rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt_ji
              · rw [hj_eq] at hi_eq; exact lt_irrefl _ (hi_eq ▸ ht.2.1)
              · have := List.pairwise_iff_getElem.mp hsorted j i hj_lt hi_lt hlt_ji
                rw [hj_eq, hi_eq] at this; exact absurd ht.2.1 (not_lt.mpr (le_of_lt this))
            exact ⟨⟨i, hi_lt_j⟩, Finset.mem_univ _, hi_eq⟩
        subst hj_eq_c; exact ⟨hj_lt, hj_eq⟩
      have hclen : phase1Len (Mtot m) E' + (codedSlots code.σ E).length = n := by
        rw [hlen]; have := reorderList_length code.σ E; unfold reorderList at this; rw [List.length_append] at this; exact this
      have hc_lt_n : phase1Len (Mtot m) E' + c < n := by omega
      change (if hc : phase1Len (Mtot m) E' + c < n then twoPhaseObs tp k M E' ⟨phase1Len (Mtot m) E' + c, hc⟩ else none) = _
      rw [dif_pos hc_lt_n]
      have hE'_c : E' ⟨phase1Len (Mtot m) E' + c, hc_lt_n⟩ = E s := by
        change E ((reorderList code.σ E)[phase1Len (Mtot m) E' + c]'_) = E s
        have hge : ((List.finRange (Mtot m)).flatMap (freshSlots code.σ E)).length ≤ phase1Len (Mtot m) E' + c := by
          rw [hlen]; omega
        congr 1
        conv_lhs => arg 1; unfold reorderList
        rw [List.getElem_append_right hge]
        have hidx_eq : phase1Len (Mtot m) E' + c - ((List.finRange (Mtot m)).flatMap (freshSlots code.σ E)).length = c := by
          rw [hlen]; omega
        simp only [hidx_eq, hc_lt_coded.2]
      unfold twoPhaseObs
      rw [hE'_c]
      split_ifs with hk
      · congr 1
        -- `twoPhaseTx tp M E' ⟨n1 + c, _⟩ = code.encStar s M (E|_{< s})`!
        have hnotlt : ¬ prefixNonempty E' ⟨phase1Len (Mtot m) E' + c, hc_lt_n⟩ < Mtot m := by
          have hpre := extractPrefix_isPhase1Prefix (Mtot m) E' hdone
          have hge := prefixNonempty_concatE_ge (phase1Len_le (Mtot m) E') hpre (extractSuffix (Mtot m) E')
            ⟨phase1Len (Mtot m) E' + c, hc_lt_n⟩ (Nat.le_add_right _ _)
          rw [concatE_extract] at hge; exact not_lt.mpr hge
        unfold twoPhaseTx
        rw [dif_neg hnotlt, dif_pos (Nat.le_add_right (phase1Len (Mtot m) E') c)]
        dsimp only [tp, reorderToTwoPhase]
        -- Show `simState` on `List.ofFn (E2|_{< c})` agrees with `E|_{< s}` and locates `s` uniquely!
        have hE2pre_eq : List.ofFn (fun j : Fin (phase1Len (Mtot m) E' + c - phase1Len (Mtot m) E') =>
            E' ⟨phase1Len (Mtot m) E' + j.1, by omega⟩) =
            ((codedSlots code.σ E).map E).take c := by
          refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
          rw [List.getElem_ofFn, List.getElem_take, List.getElem_map]
          change E ((reorderList code.σ E)[phase1Len (Mtot m) E' + j]'_) = E ((codedSlots code.σ E)[j]'_)
          have hge : ((List.finRange (Mtot m)).flatMap (freshSlots code.σ E)).length ≤ phase1Len (Mtot m) E' + j := by
            rw [hlen]; omega
          congr 1
          conv_lhs => arg 1; unfold reorderList
          rw [List.getElem_append_right hge]
          congr 1; rw [hlen]; omega
        have hruns_e : phase1Runs (Mtot m) (fun i : Fin (phase1Len (Mtot m) E') =>
            E' ⟨i.1, lt_of_lt_of_le i.2 (phase1Len_le (Mtot m) E')⟩) =
            fun idx => (freshSlots code.σ E idx).map E := hruns_fn
        suffices hmain : ∀ (runs : Fin (Mtot m) → List (Finset (Fin 4))) (coded : List (Finset (Fin 4))),
            runs = (fun idx => (freshSlots code.σ E idx).map E) →
            coded = ((codedSlots code.σ E).map E).take c →
            (if hex : ∃ s' : Fin n, (simState code.σ runs coded n le_rfl).2.2.2 s' =
                some (phase1Len (Mtot m) E' + c - phase1Len (Mtot m) E') then
              code.encStar (Classical.choose hex) M (fun i =>
                (simState code.σ runs coded n le_rfl).1 ⟨i.1, lt_trans i.2 (Classical.choose hex).2⟩)
            else Classical.arbitrary Fq) =
            code.encStar s M (fun i => E ⟨i.1, lt_trans i.2 s.2⟩) from
          hmain _ _ hruns_e hE2pre_eq
        rintro _ _ rfl rfl
        -- Up to step `s.1 + 1`, `((codedSlots code.σ E).map E).take c` matches `codedSlots` on all `< c` coded slots!
        have hsim_s := simState_reorderE code E hrel s.1 (le_of_lt s.2) (((codedSlots code.σ E).map E).take c)
          (fun j hj => by
            have hjc : j < c := hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_take, List.length_map]; omega),
              Option.getD_some, List.getElem_take, List.getElem_map])
        -- Notice `simState` at `n` agrees with `simState` at `k` for all indices `< k`!
        have hsim_prefix : ∀ (runs : Fin (Mtot m) → List (Finset (Fin 4))) (coded : List (Finset (Fin 4)))
            (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (i : Fin a),
            (simState code.σ runs coded b hb).1 ⟨i.1, lt_of_lt_of_le i.2 hab⟩ =
              (simState code.σ runs coded a (le_trans hab hb)).1 i ∧
            (simState code.σ runs coded b hb).2.2.2 ⟨i.1, lt_of_lt_of_le i.2 hab⟩ =
              (simState code.σ runs coded a (le_trans hab hb)).2.2.2 i := by
          intro runs coded a b hab hb
          induction b with
          | zero => intro i; exact absurd i.2 (by omega)
          | succ b ihb =>
            intro i
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact ⟨rfl, rfl⟩
            · have hi_b : i.1 < b := lt_of_lt_of_le i.2 (Nat.le_of_lt_succ hlt)
              have ⟨h1, h2⟩ := ihb (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hb) i
              constructor
              · conv_lhs => unfold simState
                dsimp only
                cases code.σ ⟨b, hb⟩ (simState code.σ runs coded b (Nat.le_of_succ_le hb)).1 <;>
                  simp [hi_b, h1]
              · conv_lhs => unfold simState
                dsimp only
                cases code.σ ⟨b, hb⟩ (simState code.σ runs coded b (Nat.le_of_succ_le hb)).1 <;>
                  simp [hi_b, h2]
        -- Also at step `s.1 + 1`, `st.2.2.2 s = some c` (and for `i < s`, `st.2.2.2 i ≠ some c`,
        -- and for `i > s`, `uC` is already `≥ c + 1`, so `st.2.2.2 i ≠ some c`!).
        have hsim_s1_pos : (simState code.σ (fun idx => (freshSlots code.σ E idx).map E)
            (((codedSlots code.σ E).map E).take c) (s.1 + 1) s.2).2.2.2 ⟨s.1, Nat.lt_succ_self s.1⟩ = some c := by
          conv_lhs => unfold simState
          dsimp only
          have hEpre_eq : (simState code.σ (fun idx => (freshSlots code.σ E idx).map E)
              (((codedSlots code.σ E).map E).take c) s.1 (le_of_lt s.2)).1 =
              fun i : Fin s.1 => E ⟨i.1, lt_trans i.2 s.2⟩ := funext hsim_s.1
          rw [hEpre_eq, hσ]; dsimp only
          simp only [lt_irrefl, dite_false, hsim_s.2.2.1]; rfl
        have hsim_uC_mono : ∀ (runs : Fin (Mtot m) → List (Finset (Fin 4))) (coded : List (Finset (Fin 4)))
            (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n),
            (simState code.σ runs coded a (le_trans hab hb)).2.2.1 ≤
              (simState code.σ runs coded b hb).2.2.1 := by
          intro runs coded a b hab hb
          induction b with
          | zero => cases Nat.le_zero.mp hab; exact le_rfl
          | succ b ihb =>
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            · have hle := ihb (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hb)
              conv_rhs => unfold simState
              dsimp only
              cases code.σ ⟨b, hb⟩ (simState code.σ runs coded b (Nat.le_of_succ_le hb)).1 with
              | some _ => exact hle
              | none => exact le_trans hle (Nat.le_succ _)
        have hsim_uC_s1 : (simState code.σ (fun idx => (freshSlots code.σ E idx).map E)
            (((codedSlots code.σ E).map E).take c) (s.1 + 1) s.2).2.2.1 = c + 1 := by
          conv_lhs => unfold simState
          dsimp only
          have hEpre_eq : (simState code.σ (fun idx => (freshSlots code.σ E idx).map E)
              (((codedSlots code.σ E).map E).take c) s.1 (le_of_lt s.2)).1 =
              fun i : Fin s.1 => E ⟨i.1, lt_trans i.2 s.2⟩ := funext hsim_s.1
          rw [hEpre_eq, hσ]; dsimp only
          rw [hsim_s.2.2.1]
        have hst_s : (simState code.σ (fun idx => (freshSlots code.σ E idx).map E)
            (((codedSlots code.σ E).map E).take c) n le_rfl).2.2.2 s = some c := by
          have := (hsim_prefix (fun idx => (freshSlots code.σ E idx).map E) (((codedSlots code.σ E).map E).take c) (s.1 + 1) n s.2 le_rfl ⟨s.1, Nat.lt_succ_self s.1⟩).2
          rw [hsim_s1_pos] at this; exact this
        have hc_sub : phase1Len (Mtot m) E' + c - phase1Len (Mtot m) E' = c := by omega
        have hex : ∃ s' : Fin n, (simState code.σ (fun idx => (freshSlots code.σ E idx).map E)
            (((codedSlots code.σ E).map E).take c) n le_rfl).2.2.2 s' =
            some (phase1Len (Mtot m) E' + c - phase1Len (Mtot m) E') :=
          ⟨s, by rw [hc_sub]; exact hst_s⟩
        rw [dif_pos hex]
        -- Show `Classical.choose h = s` for any proof `h` of the same existential!
        have hch : ∀ (h : ∃ s' : Fin n, (simState code.σ (fun idx => (freshSlots code.σ E idx).map E)
            (((codedSlots code.σ E).map E).take c) n le_rfl).2.2.2 s' =
            some (phase1Len (Mtot m) E' + c - phase1Len (Mtot m) E')),
            Classical.choose h = s := by
          intro h
          let s' := Classical.choose h
          have hs' : (simState code.σ (fun idx => (freshSlots code.σ E idx).map E)
              (((codedSlots code.σ E).map E).take c) n le_rfl).2.2.2 s' = some c :=
            (Classical.choose_spec h).trans (congrArg some hc_sub)
          by_contra hne_s
          rcases lt_or_gt_of_ne (fun h => hne_s (Fin.ext h)) with hlt | hgt
          · -- `s' < s`: then `st.2.2.2 s'` is `some c'` with `c' < c` (or `none`)!
            have h1 := (hsim_prefix (fun idx => (freshSlots code.σ E idx).map E) (((codedSlots code.σ E).map E).take c) s.1 n (le_of_lt s.2) le_rfl ⟨s'.1, hlt⟩).2
            rw [hs'] at h1
            have h2 := hsim_s.2.2.2 ⟨s'.1, hlt⟩
            rw [← h1] at h2
            split_ifs at h2 with hn
            · have hc' : c = (Finset.univ.filter (fun t : Fin n => t.1 < s'.1 ∧ slotTag code.σ E t = none)).card :=
                Option.some.inj h2
              have hlt_c : (Finset.univ.filter (fun t : Fin n => t.1 < s'.1 ∧ slotTag code.σ E t = none)).card < c := by
                have hss : Finset.univ.filter (fun t : Fin n => t.1 < s'.1 ∧ slotTag code.σ E t = none) ⊂
                    Finset.univ.filter (fun t : Fin n => t.1 < s.1 ∧ slotTag code.σ E t = none) := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun t ht => by
                    rw [Finset.mem_filter] at ht ⊢
                    exact ⟨Finset.mem_univ _, lt_trans ht.2.1 hlt, ht.2.2⟩, fun hEq => ?_⟩
                  have hm : s' ∈ Finset.univ.filter (fun t : Fin n => t.1 < s.1 ∧ slotTag code.σ E t = none) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hn⟩
                  rw [← hEq, Finset.mem_filter] at hm; exact lt_irrefl _ hm.2.1
                exact Finset.card_lt_card hss
              omega
          · -- `s < s'`: at step `s'.1 + 1`, `uC` before `s'` is `≥ c + 1`, so `st.2.2.2 s'` cannot be `some c`!
            have h1 := (hsim_prefix (fun idx => (freshSlots code.σ E idx).map E) (((codedSlots code.σ E).map E).take c) (s'.1 + 1) n s'.2 le_rfl ⟨s'.1, Nat.lt_succ_self s'.1⟩).2
            rw [hs'] at h1
            have hge := hsim_uC_mono (fun idx => (freshSlots code.σ E idx).map E)
              (((codedSlots code.σ E).map E).take c) (s.1 + 1) s'.1 hgt (le_of_lt s'.2)
            rw [hsim_uC_s1] at hge
            unfold simState at h1; dsimp only at h1
            cases hσ' : code.σ ⟨s'.1, s'.2⟩ (simState code.σ (fun idx => (freshSlots code.σ E idx).map E)
                (((codedSlots code.σ E).map E).take c) s'.1 (le_of_lt s'.2)).1 with
            | some _ => rw [hσ'] at h1; simp at h1
            | none =>
              rw [hσ'] at h1
              simp only [lt_irrefl, dite_false] at h1
              have heq_uC : c = (simState code.σ (fun idx => (freshSlots code.σ E idx).map E)
                  (((codedSlots code.σ E).map E).take c) s'.1 (le_of_lt s'.2)).2.2.1 :=
                Option.some.inj h1
              omega
        -- Finally, since `Classical.choose _ = s` and `st.1|_{< s} = E|_{< s}`, `encStar` matches!
        have hfun : ∀ (s' : Fin n) (_ : s' = s),
            code.encStar s' M (fun i =>
              (simState code.σ (fun idx => (freshSlots code.σ E idx).map E)
                (((codedSlots code.σ E).map E).take c) n le_rfl).1 ⟨i.1, lt_trans i.2 s'.2⟩) =
            code.encStar s M (fun i => E ⟨i.1, lt_trans i.2 s.2⟩) := by
          intro s' hs'
          cases hs'
          congr 1; funext i
          rw [(hsim_prefix (fun idx => (freshSlots code.σ E idx).map E) (((codedSlots code.σ E).map E).take c) s.1 n (le_of_lt s.2) le_rfl i).1, hsim_s.1 i]
        exact hfun _ (hch _)
      · rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [tp, reorderToTwoPhase]
    dsimp only [E'] at hruns_fn hsuf
    simp only [hruns_fn, hsuf, hst1]
    congr 1
    exact hySim_eq _

open Classical in
/-- Error bound for `reorderToTwoPhase`: `twoPhaseErrorProb P (reorderToTwoPhase code) ≤ 9 * ufErrorProb P code`. -/
theorem reorderToTwoPhase_err_le.{u} {Fq : Type u} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    {n : ℕ} {m : Fin 4 → ℕ} (P : ReceptionLaw 4) (code : UncodedFirstCode Fq n m) :
    letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    twoPhaseErrorProb P (reorderToTwoPhase code) ≤ 9 * ufErrorProb P code := by
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  let tp := reorderToTwoPhase code
  -- Prove for each receiver `k : Fin 4`: `twoPhaseRecvErr P tp k ≤ ufRecvErr P code k + Pr[¬ allReleased]`.
  let goodUF := Finset.univ.filter (fun E : Fin n → Finset (Fin 4) => allReleased code.σ E)
  let imgUF := goodUF.image (reorderE code.σ)
  have himg_sum : ∑ E' ∈ imgUF, (iidDist P n).pmf E' = ∑ E ∈ goodUF, (iidDist P n).pmf E := by
    rw [Finset.sum_image (fun E₁ h₁ E₂ h₂ hEq =>
      reorderE_injOn_allReleased code (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hEq)]
    exact Finset.sum_congr rfl fun E _ => iidDist_reorderE P code.σ E
  have hnot_img : ∑ E' ∈ Finset.univ \ imgUF, (iidDist P n).pmf E' =
      ∑ E : Fin n → Finset (Fin 4), if ¬ allReleased code.σ E then (iidDist P n).pmf E else 0 := by
    have h1 : (∑ E' ∈ Finset.univ \ imgUF, (iidDist P n).pmf E') + (∑ E' ∈ imgUF, (iidDist P n).pmf E') = 1 := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
      exact (iidDist P n).sum_one
    have h2 : (∑ E : Fin n → Finset (Fin 4), if ¬ allReleased code.σ E then (iidDist P n).pmf E else 0) +
        (∑ E ∈ goodUF, (iidDist P n).pmf E) = 1 := by
      have hg : ∑ E ∈ goodUF, (iidDist P n).pmf E =
          ∑ E : Fin n → Finset (Fin 4), if allReleased code.σ E then (iidDist P n).pmf E else 0 := by
        rw [Finset.sum_filter]
      rw [hg, ← Finset.sum_add_distrib]
      convert (iidDist P n).sum_one using 2 with E
      split_ifs <;> ring
    linarith
  have hrecv : ∀ {Y : Type u} [Fintype Y] (k : Fin 4) (Mproj : Msg4 Fq m → Y)
      (decTP : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → Y)
      (decUF : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → Y)
      (hsim : ∀ M E, allReleased code.σ E →
        decTP (twoPhaseObs tp k M (reorderE code.σ E)) (reorderE code.σ E) =
        decUF (ufObs code k M E) E),
      estErrorProb (((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)).map
        fun p => (Mproj p.1, (twoPhaseObs tp k p.1 p.2, p.2))) (fun o => decTP o.1 o.2) ≤
      estErrorProb (((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)).map
        fun p => (Mproj p.1, (ufObs code k p.1 p.2, p.2))) (fun o => decUF o.1 o.2) +
      (∑ E : Fin n → Finset (Fin 4), if ¬ allReleased code.σ E then (iidDist P n).pmf E else 0) := by
    intro Y _ k Mproj decTP decUF hsim
    rw [estErrorProb_map_eq_reord, estErrorProb_map_eq_reord, ← hnot_img]
    let errTP (E' : Fin n → Finset (Fin 4)) : ℝ :=
      ∑ M : Msg4 Fq m, if decTP (twoPhaseObs tp k M E') E' ≠ Mproj M then
        (ProbDist.uniform (α := Msg4 Fq m)).pmf M else 0
    let errUF (E : Fin n → Finset (Fin 4)) : ℝ :=
      ∑ M : Msg4 Fq m, if decUF (ufObs code k M E) E ≠ Mproj M then
        (ProbDist.uniform (α := Msg4 Fq m)).pmf M else 0
    have hLHS : (∑ p : Msg4 Fq m × (Fin n → Finset (Fin 4)),
        if decTP (twoPhaseObs tp k p.1 p.2) p.2 ≠ Mproj p.1 then
          ((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)).pmf p else 0) =
        ∑ E' : Fin n → Finset (Fin 4), (iidDist P n).pmf E' * errTP E' := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun E' _ => ?_
      dsimp only [errTP]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by unfold ProbDist.prod; dsimp only; split_ifs <;> ring
    have hRHS : (∑ p : Msg4 Fq m × (Fin n → Finset (Fin 4)),
        if decUF (ufObs code k p.1 p.2) p.2 ≠ Mproj p.1 then
          ((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)).pmf p else 0) =
        ∑ E : Fin n → Finset (Fin 4), (iidDist P n).pmf E * errUF E := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun E _ => ?_
      dsimp only [errUF]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by unfold ProbDist.prod; dsimp only; split_ifs <;> ring
    rw [hLHS, hRHS]
    conv_lhs => rw [← Finset.sdiff_union_of_subset (Finset.subset_univ imgUF),
      Finset.sum_union Finset.sdiff_disjoint, add_comm]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_image (fun E₁ h₁ E₂ h₂ hEq =>
        reorderE_injOn_allReleased code (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hEq)]
      have hterm : ∀ E ∈ goodUF, (iidDist P n).pmf (reorderE code.σ E) * errTP (reorderE code.σ E) =
          (iidDist P n).pmf E * errUF E := fun E hE => by
        rw [iidDist_reorderE]
        congr 1; dsimp only [errTP, errUF]
        refine Finset.sum_congr rfl fun M _ => by rw [hsim M E (Finset.mem_filter.mp hE).2]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_le_univ_sum_of_nonneg fun E => mul_nonneg ((iidDist P n).nonneg E)
        (Finset.sum_nonneg fun M _ => by split_ifs <;> [exact (ProbDist.uniform (α := Msg4 Fq m)).nonneg M; exact le_rfl])
    · refine Finset.sum_le_sum fun E' _ => ?_
      have herr_le1 : errTP E' ≤ 1 := by
        dsimp only [errTP]
        calc _ ≤ ∑ M : Msg4 Fq m, (ProbDist.uniform (α := Msg4 Fq m)).pmf M :=
              Finset.sum_le_sum fun M _ => by split_ifs <;> [exact le_rfl; exact (ProbDist.uniform (α := Msg4 Fq m)).nonneg M]
          _ = 1 := (ProbDist.uniform (α := Msg4 Fq m)).sum_one
      calc (iidDist P n).pmf E' * errTP E' ≤ (iidDist P n).pmf E' * 1 :=
            mul_le_mul_of_nonneg_left herr_le1 ((iidDist P n).nonneg E')
        _ = (iidDist P n).pmf E' := mul_one _
  have hbad := prob_not_allReleased_le hq P code
  have h0 : twoPhaseRecvErr P tp 0 ≤ 9 * ufErrorProb P code := by
    have h : twoPhaseRecvErr P tp 0 ≤ ufRecvErr P code 0 +
        (∑ E : Fin n → Finset (Fin 4), if ¬ allReleased code.σ E then (iidDist P n).pmf E else 0) :=
      hrecv 0 (fun M => M.1) tp.dec0 code.dec0 (fun M E hr => (reorderToTwoPhase_sim_eq code M E hr).1)
    linarith [ufRecvErr_le P code 0]
  have h1 : twoPhaseRecvErr P tp 1 ≤ 9 * ufErrorProb P code := by
    have h : twoPhaseRecvErr P tp 1 ≤ ufRecvErr P code 1 +
        (∑ E : Fin n → Finset (Fin 4), if ¬ allReleased code.σ E then (iidDist P n).pmf E else 0) :=
      hrecv 1 (fun M => M.2.1) tp.dec1 code.dec1 (fun M E hr => (reorderToTwoPhase_sim_eq code M E hr).2.1)
    linarith [ufRecvErr_le P code 1]
  have h2 : twoPhaseRecvErr P tp 2 ≤ 9 * ufErrorProb P code := by
    have h : twoPhaseRecvErr P tp 2 ≤ ufRecvErr P code 2 +
        (∑ E : Fin n → Finset (Fin 4), if ¬ allReleased code.σ E then (iidDist P n).pmf E else 0) :=
      hrecv 2 (fun M => M.2.2.1) tp.dec2 code.dec2 (fun M E hr => (reorderToTwoPhase_sim_eq code M E hr).2.2.1)
    linarith [ufRecvErr_le P code 2]
  have h3 : twoPhaseRecvErr P tp 3 ≤ 9 * ufErrorProb P code := by
    have h : twoPhaseRecvErr P tp 3 ≤ ufRecvErr P code 3 +
        (∑ E : Fin n → Finset (Fin 4), if ¬ allReleased code.σ E then (iidDist P n).pmf E else 0) :=
      hrecv 3 (fun M => M.2.2.2) tp.dec3 code.dec3 (fun M E hr => (reorderToTwoPhase_sim_eq code M E hr).2.2.2)
    linarith [ufRecvErr_le P code 3]
  unfold twoPhaseErrorProb
  exact max_le (max_le h0 h1) (max_le h2 h3)

/-- Pad a length-`n` `TwoPhaseCode` to any larger blocklength `N ≥ n` by ignoring the last `N - n`
slots, preserving the exact error probability. -/
noncomputable def padTwoPhaseCode {Fq : Type*} [Nonempty Fq] {n N : ℕ} (hN : n ≤ N) {m : Fin 4 → ℕ}
    (code : TwoPhaseCode Fq n m) : TwoPhaseCode Fq N m where
  enc2 := fun n1 h t M E2pre =>
    if hn1 : n1 ≤ n then
      if ht : n1 + t.1 < n then
        code.enc2 n1 h ⟨t.1, by omega⟩ M E2pre
      else Classical.arbitrary Fq
    else Classical.arbitrary Fq
  dec0 := fun y E => code.dec0 (fun t => y ⟨t.1, lt_of_lt_of_le t.2 hN⟩) (fun t => E ⟨t.1, lt_of_lt_of_le t.2 hN⟩)
  dec1 := fun y E => code.dec1 (fun t => y ⟨t.1, lt_of_lt_of_le t.2 hN⟩) (fun t => E ⟨t.1, lt_of_lt_of_le t.2 hN⟩)
  dec2 := fun y E => code.dec2 (fun t => y ⟨t.1, lt_of_lt_of_le t.2 hN⟩) (fun t => E ⟨t.1, lt_of_lt_of_le t.2 hN⟩)
  dec3 := fun y E => code.dec3 (fun t => y ⟨t.1, lt_of_lt_of_le t.2 hN⟩) (fun t => E ⟨t.1, lt_of_lt_of_le t.2 hN⟩)

open Classical in
lemma padTwoPhaseCode_err_eq.{u} {Fq : Type u} [Fintype Fq] [Nonempty Fq] {n N : ℕ} (hN : n ≤ N)
    {m : Fin 4 → ℕ} (P : ReceptionLaw 4) (code : TwoPhaseCode Fq n m) :
    twoPhaseErrorProb P (padTwoPhaseCode hN code) = twoPhaseErrorProb P code := by
  have hobs_restrict : ∀ (k : Fin 4) (M : Msg4 Fq m) (E1 : Fin n → Finset (Fin 4))
      (E2 : Fin (N - n) → Finset (Fin 4)) (t : Fin n),
      twoPhaseObs (padTwoPhaseCode hN code) k M (concatE hN E1 E2) ⟨t.1, lt_of_lt_of_le t.2 hN⟩ =
      twoPhaseObs code k M E1 t := by
    intro k M E1 E2 t
    unfold twoPhaseObs
    simp only [concatE, t.2, dite_true]
    split_ifs with hk
    · congr 1
      have hpc := prefixNonempty_concatE_lt hN E1 E2 t
      unfold twoPhaseTx
      rw [hpc]
      split_ifs with hc
      · rfl
      · -- `Mtot m ≤ prefixNonempty E1 t`, so `phase1Done (Mtot m) E1` and `phase1Len (Mtot m) (concatE hN E1 E2) = phase1Len (Mtot m) E1 ≤ t.1 < n`!
        have hdone1 : phase1Done (Mtot m) E1 := by
          unfold phase1Done; rw [nonemptySlots_length]
          have hle : prefixNonempty E1 t ≤ countPred (fun S : Finset (Fin 4) => S.Nonempty) E1 :=
            Finset.card_le_card fun s hs => by rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hs.2.2⟩
          omega
        have hlen_eq : phase1Len (Mtot m) (concatE hN E1 E2) = phase1Len (Mtot m) E1 := by
          unfold phase1Len
          have hsl := nonemptySlots_concatE hN E1 E2
          by_cases hM : Mtot m = 0
          · simp [hM]
          · have hMp : 0 < Mtot m := Nat.pos_of_ne_zero hM
            have hdoneN : phase1Done (Mtot m) (concatE hN E1 E2) := by
              unfold phase1Done at hdone1 ⊢; rw [hsl, List.length_append, List.length_map]; omega
            rw [dif_pos ⟨hMp, hdoneN⟩, dif_pos ⟨hMp, hdone1⟩]
            congr 1
            have hlt_l : Mtot m - 1 < ((nonemptySlots E1).map (fun t => (⟨t.1, lt_of_lt_of_le t.2 hN⟩ : Fin N))).length := by
              unfold phase1Done at hdone1; rw [List.length_map]; omega
            have heq_e : (nonemptySlots (concatE hN E1 E2))[Mtot m - 1]'(by unfold phase1Done at hdoneN; omega) =
                ((nonemptySlots E1).map (fun t => (⟨t.1, lt_of_lt_of_le t.2 hN⟩ : Fin N)))[Mtot m - 1]'hlt_l := by
              simp only [hsl]
              exact List.getElem_append_left hlt_l
            rw [heq_e, List.getElem_map]
        have hlen_le_t : phase1Len (Mtot m) E1 ≤ t.1 := by
          by_cases hM : Mtot m = 0
          · simp [phase1Len, hM]
          · have hMp : 0 < Mtot m := Nat.pos_of_ne_zero hM
            unfold phase1Len; rw [dif_pos ⟨hMp, hdone1⟩]
            -- Since `Mtot m ≤ prefixNonempty E1 t`, the `(Mtot m - 1)`-th nonempty slot of `E1` is `< t.1`!
            have hsorted : (nonemptySlots E1).Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
            have hltM1 : Mtot m - 1 < (nonemptySlots E1).length := by unfold phase1Done at hdone1; omega
            by_contra hge
            have hle_t : t.1 ≤ ((nonemptySlots E1)[Mtot m - 1]'hltM1).1 := by omega
            -- Then every nonempty slot `< t.1` has index `< Mtot m - 1`, so `prefixNonempty E1 t ≤ Mtot m - 1`!
            have hcnt_le : prefixNonempty E1 t ≤ Mtot m - 1 := by
              unfold prefixNonempty
              have hinj : (Finset.univ.filter (fun s : Fin n => s.1 < t.1 ∧ (E1 s).Nonempty)).card ≤
                  (Finset.range (Mtot m - 1)).card := by
                refine Finset.card_le_card_of_injOn (fun s => (nonemptySlots E1).idxOf s) ?_ ?_
                · intro s hs
                  rw [Finset.mem_coe, Finset.mem_filter] at hs
                  have hms : s ∈ nonemptySlots E1 := by
                    unfold nonemptySlots; rw [List.mem_filter]; exact ⟨List.mem_finRange s, decide_eq_true hs.2.2⟩
                  rw [Finset.mem_coe, Finset.mem_range]
                  have hidx_lt := List.idxOf_lt_length_of_mem hms
                  have hget := List.getElem_idxOf hidx_lt
                  by_contra hge_i
                  rcases eq_or_lt_of_le (Nat.le_of_not_lt hge_i) with hEq | hgt_i
                  · dsimp only at hEq
                    have hget' : (nonemptySlots E1)[Mtot m - 1]'hltM1 = s := by
                      simpa [hEq] using hget
                    rw [hget'] at hle_t; omega
                  · have hlt_v := List.pairwise_iff_getElem.mp hsorted (Mtot m - 1) ((nonemptySlots E1).idxOf s)
                      hltM1 hidx_lt hgt_i
                    rw [hget] at hlt_v
                    have hlt_val : ((nonemptySlots E1)[Mtot m - 1]'hltM1).1 < s.1 := hlt_v
                    omega
                · intro s₁ hs₁ s₂ hs₂ hEq
                  rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
                  have hm1 : s₁ ∈ nonemptySlots E1 := by unfold nonemptySlots; rw [List.mem_filter]; exact ⟨List.mem_finRange _, decide_eq_true hs₁.2.2⟩
                  have hm2 : s₂ ∈ nonemptySlots E1 := by unfold nonemptySlots; rw [List.mem_filter]; exact ⟨List.mem_finRange _, decide_eq_true hs₂.2.2⟩
                  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)
                  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)
                  rw [← h1, ← h2]; congr 1
              simpa using hinj
            omega
        have hlen_le_n : phase1Len (Mtot m) E1 ≤ n := phase1Len_le (Mtot m) E1
        dsimp only [padTwoPhaseCode]
        generalize_proofs pf1 pf2 pf3 pf4 pf5 pf6
        revert pf1 pf2 pf3 pf4 pf5 pf6
        rw [hlen_eq]
        intro pf1 pf2 pf3 pf4 pf5 pf6
        rw [dif_pos hlen_le_t, dif_pos hlen_le_t, dif_pos hlen_le_n, dif_pos (by omega : phase1Len (Mtot m) E1 + (t.1 - phase1Len (Mtot m) E1) < n)]
        congr 1
        · funext i; simp [concatE, lt_of_lt_of_le i.2 hlen_le_n]
        · funext j; simp [concatE, show phase1Len (Mtot m) E1 + j.1 < n by omega]
    · rfl
  -- Hence each receiver's error probability is unchanged by marginalizing over `E2 : Fin (N - n) → Finset (Fin 4)`!
  have hrecv : ∀ k : Fin 4, twoPhaseRecvErr P (padTwoPhaseCode hN code) k = twoPhaseRecvErr P code k := by
    intro k
    let eE : (Fin n → Finset (Fin 4)) × (Fin (N - n) → Finset (Fin 4)) ≃ (Fin N → Finset (Fin 4)) :=
      { toFun := fun p => concatE hN p.1 p.2
        invFun := fun E => (fun i => E ⟨i.1, lt_of_lt_of_le i.2 hN⟩, fun j => E ⟨n + j.1, by omega⟩)
        left_inv := fun ⟨E1, E2⟩ => Prod.ext
          (funext fun i => by simp [concatE, i.2])
          (funext fun j => by
            have hnot : ¬ (n + j.1 < n) := by omega
            dsimp only [concatE]
            rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega)
        right_inv := fun E => funext fun t => by
          dsimp only [concatE]; split_ifs with ht
          · rfl
          · congr 1; apply Fin.ext; dsimp only; omega }
    have hgen : ∀ {Y : Type u} [Fintype Y] (Mproj : Msg4 Fq m → Y)
        (dec : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → Y),
        estErrorProb (((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P N)).map
          fun p => (Mproj p.1, (twoPhaseObs (padTwoPhaseCode hN code) k p.1 p.2, p.2)))
          (fun o => dec (fun t => o.1 ⟨t.1, lt_of_lt_of_le t.2 hN⟩) (fun t => o.2 ⟨t.1, lt_of_lt_of_le t.2 hN⟩)) =
        estErrorProb (((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)).map
          fun p => (Mproj p.1, (twoPhaseObs code k p.1 p.2, p.2))) (fun o => dec o.1 o.2) := by
      intro Y _ Mproj dec
      rw [estErrorProb_map_eq_reord, estErrorProb_map_eq_reord]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [← Equiv.sum_comp eE, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun E1 _ => ?_
      have hcond : ∀ E2 : Fin (N - n) → Finset (Fin 4),
          dec (fun t => twoPhaseObs (padTwoPhaseCode hN code) k M (eE (E1, E2)) ⟨t.1, lt_of_lt_of_le t.2 hN⟩)
              (fun t => eE (E1, E2) ⟨t.1, lt_of_lt_of_le t.2 hN⟩) =
          dec (twoPhaseObs code k M E1) E1 := fun E2 => by
        congr 1
        · funext t; exact hobs_restrict k M E1 E2 t
        · funext t; simp [eE, concatE, t.2]
      simp_rw [hcond]
      split_ifs
      · simp_rw [show ∀ E2, ((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P N)).pmf (M, eE (E1, E2)) =
            ((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)).pmf (M, E1) * (iidDist P (N - n)).pmf E2 from
          fun E2 => by
            change (ProbDist.uniform (α := Msg4 Fq m)).pmf M * (iidDist P N).pmf (concatE hN E1 E2) =
              ((ProbDist.uniform (α := Msg4 Fq m)).pmf M * (iidDist P n).pmf E1) * (iidDist P (N - n)).pmf E2
            rw [iidDist_concatE P hN E1 E2]; ring]
        rw [← Finset.mul_sum, (iidDist P (N - n)).sum_one, mul_one]
      · exact Finset.sum_const_zero
    fin_cases k
    · exact hgen (fun M => M.1) code.dec0
    · exact hgen (fun M => M.2.1) code.dec1
    · exact hgen (fun M => M.2.2.1) code.dec2
    · exact hgen (fun M => M.2.2.2) code.dec3
  unfold twoPhaseErrorProb
  rw [hrecv 0, hrecv 1, hrecv 2, hrecv 3]

/-- **Lemma 5 (`lem:reorder`)**: For any uncoded-first code of length `n` and any `δ > 0`,
there exists a two-phase code of length `⌈(1 + δ) n⌉` for the same messages with error
probability at most `9 * ufErrorProb P code` (hence `→ 0` whenever `ufErrorProb → 0`). -/
theorem lemma_reordering {Fq : Type*} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    {n : ℕ} {m : Fin 4 → ℕ} (P : ReceptionLaw 4) (code : UncodedFirstCode Fq n m)
    {δ : ℝ} (hδ : 0 < δ) :
    letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    ∃ tp : TwoPhaseCode Fq (Nat.ceil ((1 + δ) * (n : ℝ))) m,
      twoPhaseErrorProb P tp ≤ 9 * ufErrorProb P code := by
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  have hle : n ≤ Nat.ceil ((1 + δ) * (n : ℝ)) := by
    have h1 : (n : ℝ) ≤ (1 + δ) * (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  refine ⟨padTwoPhaseCode hle (reorderToTwoPhase code), ?_⟩
  rw [padTwoPhaseCode_err_eq]
  exact reorderToTwoPhase_err_le hq P code

/-- **Theorem 3 (`thm:uncoded`)**: For any four-receiver erasure broadcast channel `P` with
`p(k) > 0` for every `k`, if rate vector `R ≥ 0` is achievable by uncoded-first codes over
`Fq` (`2 ≤ |Fq|`), then `Ψ(R) ≤ 1`. -/
theorem theorem_uncoded_first_converse {Fq : Type*} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    (P : ReceptionLaw 4) (hp : ∀ k : Fin 4, 0 < pRec P {k})
    (R : Fin 4 → ℝ) (hR : ∀ k : Fin 4, 0 ≤ R k)
    (nSeq : ℕ → ℕ) (mSeq : ℕ → Fin 4 → ℕ)
    (ufSeq : ∀ j, UncodedFirstCode Fq (nSeq j) (mSeq j))
    (hn_top : ∀ N : ℕ, ∃ J, ∀ j ≥ J, N ≤ nSeq j)
    (hrate : ∀ ε > 0, ∃ J, ∀ j ≥ J, ∀ k : Fin 4, |(mSeq j k : ℝ) / (nSeq j : ℝ) - R k| ≤ ε)
    (herr : ∀ ε > 0, ∃ J, ∀ j ≥ J,
      letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
      ufErrorProb P (ufSeq j) ≤ ε) :
    Psi P R ≤ 1 := by
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  refine prop_two_phase_converse hq P hp R hR nSeq mSeq
    (fun j => reorderToTwoPhase (ufSeq j)) hn_top hrate ?_
  intro ε hε
  obtain ⟨J, hJ⟩ := herr (ε / 9) (by positivity)
  refine ⟨J, fun j hj => ?_⟩
  have h1 := reorderToTwoPhase_err_le hq P (ufSeq j)
  have h2 := hJ j hj
  linarith

end ReorderingConstruction

end InfoTheory.PaperProofs.ErasureBcPeSuboptimality
