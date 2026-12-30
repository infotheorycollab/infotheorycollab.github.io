import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SingleEditCompat
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Bridge.Coding

/-!
# Fixed-Blocklength Ingredients (Theorem 1, Part 1)

Defines and proves the finite-blocklength structural quantities needed for Theorem 1:
- `B_n n = n^2 - 2n + 2 - 2^{1-n} > 0` for `n ≥ 2`
- Exact 1-deletion + 1-replacement collision count `A_coeff n x y`, `b_func n x`, and
  `E_{U_n}[b_func n X] = B_n n`
- Single-deletion and single-replacement channels `delChannel n`, `insChannel n`, their mutual
  informations `D_n n P`, `R_n n P`, and the exact uniform-input values
  `D_n n U_n = R_n n U_n = n - 1 - log2 n + c_n n`
- Uniform Lipschitz bound for `D_n`, `R_n`, and `shannonEntropy` on the neighborhood
  `N_nbhd n = {P | ∀ x, 2^{-(n+1)} ≤ P.pmf x}`
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ## The constant `B_n` and `E_{U_n}[b(X)] = B_n` -/

/-- The fixed-blocklength violation constant `B_n = n^2 - 2n + 2 - 2^{1-n}`. -/
noncomputable def B_n (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2 - (2 : ℝ) ^ (1 - (n : ℤ))

lemma B_n_pos (n : ℕ) (hn : 2 ≤ n) : 0 < B_n n := by
  unfold B_n
  have h1 : (2 : ℝ) ^ (1 - (n : ℤ)) ≤ 1 := by
    have hexp : (1 - (n : ℤ)) ≤ 0 := by omega
    exact zpow_le_one_of_nonpos₀ (by norm_num) hexp
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Output list when position `a` is deleted and position `b ≠ a` is replaced by `(b1, b2)`. -/
def delInsOutList {n : ℕ} (x : Fin n → Bool) (a b : Fin n) (b1 b2 : Bool) : List Bool :=
  idsOutList (List.ofFn x)
    (List.ofFn (Function.update (Function.update (fun _ : Fin n => Edit.K) a Edit.D) b Edit.I))
    (List.ofFn (fun _ : Fin n => (b1, b2)))

lemma delInsOutList_length {n : ℕ} (x : Fin n → Bool) (a b : Fin n) (hab : a ≠ b) (b1 b2 : Bool) :
    (delInsOutList x a b b1 b2).length = n := by
  unfold delInsOutList
  rw [idsOutList_length_eq_sum]
  have hsum : ∑ i : Fin n, editLen (Function.update (Function.update (fun _ : Fin n => Edit.K) a Edit.D) b Edit.I i) = n := by
    have hsplit : ∀ i : Fin n,
        editLen (Function.update (Function.update (fun _ : Fin n => Edit.K) a Edit.D) b Edit.I i) =
        if i = b then 2 else if i = a then 0 else 1 := by
      intro i
      by_cases hib : i = b
      · subst hib; simp [editLen]
      · rw [Function.update_of_ne hib]
        by_cases hia : i = a
        · subst hia; simp [hib, editLen]
        · rw [Function.update_of_ne hia]; simp [hib, hia, editLen]
    simp_rw [hsplit]
    have h1 : ∑ i : Fin n, (if i = b then 2 else if i = a then 0 else 1) =
        2 + ∑ i ∈ Finset.univ.erase b, (if i = a then 0 else 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp [(Finset.mem_erase.mp hi).1]
    rw [h1]
    have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
    rw [← Finset.add_sum_erase _ _ ha_mem]
    simp only [↓reduceIte, zero_add]
    have hconst : ∑ i ∈ (Finset.univ.erase b).erase a, (if i = a then 0 else 1) =
        ((Finset.univ.erase b).erase a).card := by
      trans ∑ _ ∈ (Finset.univ.erase b).erase a, 1
      · refine Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
      · simp
    rw [hconst, Finset.card_erase_of_mem ha_mem, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ, Fintype.card_fin]
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have : n ≤ 1 := by omega
      exact hab (Fin.ext (by have := a.isLt; have := b.isLt; omega))
    omega
  exact hsum

/-- Explicit element formula for `delInsOutList x a b b1 b2` when `a < b`. -/
private lemma delInsOutList_eq_append_lt {n : ℕ} (x : Fin n → Bool) (a b : Fin n)
    (hab : a.val < b.val) (b1 b2 : Bool) :
    delInsOutList x a b b1 b2 =
      (List.ofFn x).take a.val ++
      ((List.ofFn x).drop (a.val + 1)).take (b.val - a.val - 1) ++
      [b1, b2] ++
      (List.ofFn x).drop (b.val + 1) := by
  -- Induction on `n`
  induction n with
  | zero => exact a.elim0
  | succ m ih =>
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => simp at hab
      | succ b' =>
        have hne : (0 : Fin (m + 1)) ≠ b'.succ := (Fin.succ_ne_zero b').symm
        simp only [delInsOutList, List.ofFn_succ, idsOutList, Fin.val_zero, Fin.val_succ,
          List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero,
          Nat.add_sub_cancel_right]
        rw [Function.update_of_ne hne, Function.update_self]
        simp only [editOut, List.nil_append]
        have hupd : (fun i : Fin m =>
            Function.update (Function.update (fun _ : Fin (m + 1) => Edit.K) 0 Edit.D) b'.succ Edit.I i.succ) =
            Function.update (fun _ : Fin m => Edit.K) b' Edit.I := by
          ext i
          by_cases hi : i = b'
          · subst hi; simp
          · rw [Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                Function.update_of_ne (Fin.succ_ne_zero i),
                Function.update_of_ne hi]
        rw [hupd]
        exact insOutList_eq_append (fun i => x i.succ) b' b1 b2
    | succ a' =>
      cases b using Fin.cases with
      | zero => simp at hab
      | succ b' =>
        simp only [delInsOutList, List.ofFn_succ, idsOutList, Fin.val_succ,
          List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        rw [Function.update_of_ne (Fin.succ_ne_zero b').symm,
            Function.update_of_ne (Fin.succ_ne_zero a').symm]
        simp only [editOut, List.singleton_append]
        congr 1
        have hupd : (fun i : Fin m =>
            Function.update (Function.update (fun _ : Fin (m + 1) => Edit.K) a'.succ Edit.D) b'.succ Edit.I i.succ) =
            Function.update (Function.update (fun _ : Fin m => Edit.K) a' Edit.D) b' Edit.I := by
          ext i
          by_cases hib : i = b'
          · subst hib; simp
          · rw [Function.update_of_ne (fun h => hib (Fin.succ_injective _ h)),
                Function.update_of_ne hib]
            by_cases hia : i = a'
            · subst hia; simp
            · rw [Function.update_of_ne (fun h => hia (Fin.succ_injective _ h)),
                  Function.update_of_ne hia]
        rw [hupd]
        have hlt : a'.val < b'.val := by simpa using hab
        have hsub : b'.val + 1 - (a'.val + 1) - 1 = b'.val - a'.val - 1 := by omega
        rw [hsub]
        exact ih (fun i => x i.succ) a' b' hlt

/-- Explicit element formula for `delInsOutList x a b b1 b2` when `b < a`. -/
private lemma delInsOutList_eq_append_gt {n : ℕ} (x : Fin n → Bool) (a b : Fin n)
    (hba : b.val < a.val) (b1 b2 : Bool) :
    delInsOutList x a b b1 b2 =
      (List.ofFn x).take b.val ++
      [b1, b2] ++
      ((List.ofFn x).drop (b.val + 1)).take (a.val - b.val - 1) ++
      (List.ofFn x).drop (a.val + 1) := by
  induction n with
  | zero => exact a.elim0
  | succ m ih =>
    cases b using Fin.cases with
    | zero =>
      cases a using Fin.cases with
      | zero => simp at hba
      | succ a' =>
        simp only [delInsOutList, List.ofFn_succ, idsOutList, Fin.val_zero, Fin.val_succ,
          List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero,
          Function.update_self, editOut, Nat.add_sub_cancel_right]
        rw [List.append_assoc]
        congr 1
        have hupd : (fun i : Fin m =>
            Function.update (Function.update (fun _ : Fin (m + 1) => Edit.K) a'.succ Edit.D) 0 Edit.I i.succ) =
            Function.update (fun _ : Fin m => Edit.K) a' Edit.D := by
          ext i
          rw [Function.update_of_ne (Fin.succ_ne_zero i)]
          by_cases hi : i = a'
          · subst hi; simp
          · rw [Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                Function.update_of_ne hi]
        rw [hupd]
        -- `delOutList (fun i => x i.succ) a' = (List.ofFn ...).take a' ++ (List.ofFn ...).drop (a' + 1)`
        have hdel := delOutList_eq_eraseIdx (fun i => x i.succ) a'
        have herase : ((List.ofFn (fun i : Fin m => x i.succ)).eraseIdx a'.val) =
            (List.ofFn (fun i : Fin m => x i.succ)).take a'.val ++
            (List.ofFn (fun i : Fin m => x i.succ)).drop (a'.val + 1) :=
          List.eraseIdx_eq_take_drop_succ _ _
        have hsub : a'.val + 1 - 0 - 1 = a'.val := by omega
        rw [hsub, ← herase, ← hdel]
        unfold delOutList
        have hrepl : ∀ (xs : List Bool) (es : List Edit) (r1 r2 : List (Bool × Bool)),
            (∀ e ∈ es, e ≠ Edit.I) → r1.length = xs.length → r2.length = xs.length →
            idsOutList xs es r1 = idsOutList xs es r2 := by
          intro xs; induction xs with
          | nil => intros; simp [idsOutList]
          | cons hd tl ihxs =>
            intro es r1 r2 hne hr1 hr2
            cases es with
            | nil => simp [idsOutList]
            | cons e es' =>
              cases r1 with
              | nil => simp at hr1
              | cons p1 r1' =>
                cases r2 with
                | nil => simp at hr2
                | cons p2 r2' =>
                  simp only [idsOutList]
                  have he : e ≠ Edit.I := hne e (by simp)
                  have heout : editOut hd e p1 = editOut hd e p2 := by
                    cases e <;> [rfl; rfl; exact absurd rfl he]
                  rw [heout]
                  congr 1
                  exact ihxs es' r1' r2' (fun e' he' => hne e' (by simp [he'])) (by simpa using hr1) (by simpa using hr2)
        refine hrepl _ _ _ _ (fun e he => ?_) (by simp) (by simp)
        rw [List.mem_ofFn] at he
        rcases he with ⟨i, rfl⟩
        by_cases hi : i = a'
        · subst hi; simp
        · rw [Function.update_of_ne hi]; decide
    | succ b' =>
      cases a using Fin.cases with
      | zero => simp at hba
      | succ a' =>
        simp only [delInsOutList, List.ofFn_succ, idsOutList, Fin.val_succ,
          List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        rw [Function.update_of_ne (Fin.succ_ne_zero b').symm,
            Function.update_of_ne (Fin.succ_ne_zero a').symm]
        simp only [editOut, List.singleton_append]
        congr 1
        have hupd : (fun i : Fin m =>
            Function.update (Function.update (fun _ : Fin (m + 1) => Edit.K) a'.succ Edit.D) b'.succ Edit.I i.succ) =
            Function.update (Function.update (fun _ : Fin m => Edit.K) a' Edit.D) b' Edit.I := by
          ext i
          by_cases hib : i = b'
          · subst hib; simp
          · rw [Function.update_of_ne (fun h => hib (Fin.succ_injective _ h)),
                Function.update_of_ne hib]
            by_cases hia : i = a'
            · subst hia; simp
            · rw [Function.update_of_ne (fun h => hia (Fin.succ_injective _ h)),
                  Function.update_of_ne hia]
        rw [hupd]
        have hlt : b'.val < a'.val := by simpa using hba
        have hsub : a'.val + 1 - (b'.val + 1) - 1 = a'.val - b'.val - 1 := by omega
        rw [hsub]
        exact ih (fun i => x i.succ) a' b' hlt

/-- Characterization of when `delInsOutList x a b b1 b2 = List.ofFn x` for `a < b`. -/
lemma delInsOutList_eq_self_lt_iff {n : ℕ} (x : Fin n → Bool) (a b : Fin n)
    (hab : a.val < b.val) (b1 b2 : Bool) :
    delInsOutList x a b b1 b2 = List.ofFn x ↔
      (∀ i : ℕ, (hi : i < b.val - a.val - 1) → x ⟨a.val + i + 1, by omega⟩ = x ⟨a.val + i, by omega⟩) ∧
      b1 = x ⟨b.val - 1, by omega⟩ ∧ b2 = x b := by
  rw [delInsOutList_eq_append_lt x a b hab b1 b2, List.ext_getElem_iff]
  have hL1 : ((List.ofFn x).take a.val).length = a.val := by
    rw [List.length_take, List.length_ofFn]; exact Nat.min_eq_left (Nat.le_of_lt a.isLt)
  have hL2 : (((List.ofFn x).drop (a.val + 1)).take (b.val - a.val - 1)).length = b.val - a.val - 1 := by
    rw [List.length_take, List.length_drop, List.length_ofFn]; omega
  have hL3 : ((List.ofFn x).take a.val ++ ((List.ofFn x).drop (a.val + 1)).take (b.val - a.val - 1)).length = b.val - 1 := by
    rw [List.length_append, hL1, hL2]; omega
  have hL4 : ((List.ofFn x).take a.val ++ ((List.ofFn x).drop (a.val + 1)).take (b.val - a.val - 1) ++ [b1, b2]).length = b.val + 1 := by
    rw [List.length_append, hL3]; simp; omega
  have hlen : ((List.ofFn x).take a.val ++ ((List.ofFn x).drop (a.val + 1)).take (b.val - a.val - 1) ++
      [b1, b2] ++ (List.ofFn x).drop (b.val + 1)).length = n := by
    rw [List.length_append, hL4, List.length_drop, List.length_ofFn]; omega
  simp only [hlen, List.length_ofFn, true_and]
  constructor
  · intro hall
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · have hget := hall (a.val + i) (by omega) (by omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_right (by omega), List.getElem_take, List.getElem_drop,
          List.getElem_ofFn, List.getElem_ofFn] at hget
      have hidx : a.val + 1 + (a.val + i - ((List.ofFn x).take a.val).length) = a.val + i + 1 := by
        rw [hL1]; omega
      convert hget using 2
      exact Fin.ext hidx.symm
    · have hget := hall (b.val - 1) (by omega) (by omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
          List.getElem_ofFn] at hget
      have hidx : b.val - 1 - ((List.ofFn x).take a.val ++ ((List.ofFn x).drop (a.val + 1)).take (b.val - a.val - 1)).length = 0 := by
        rw [hL3]; omega
      simp only [hidx, List.getElem_cons_zero] at hget
      exact hget
    · have hget := hall b.val b.isLt b.isLt
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
          List.getElem_ofFn] at hget
      have hidx : b.val - ((List.ofFn x).take a.val ++ ((List.ofFn x).drop (a.val + 1)).take (b.val - a.val - 1)).length = 1 := by
        rw [hL3]; omega
      simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero] at hget
      exact hget
  · rintro ⟨hmid, hb1, hb2⟩ i hi _
    rw [List.getElem_ofFn]
    by_cases c1 : i < a.val
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
    · by_cases c2 : i < b.val - 1
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by omega), List.getElem_take, List.getElem_drop,
            List.getElem_ofFn]
        have h := hmid (i - a.val) (by omega)
        have h1 : a.val + 1 + (i - ((List.ofFn x).take a.val).length) = a.val + (i - a.val) + 1 := by
          rw [hL1]; omega
        have h2 : a.val + (i - a.val) = i := by omega
        convert h using 2
        · exact Fin.ext h1
        · exact Fin.ext h2.symm
      · by_cases c3 : i = b.val - 1
        · subst c3
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hidx : b.val - 1 - ((List.ofFn x).take a.val ++ ((List.ofFn x).drop (a.val + 1)).take (b.val - a.val - 1)).length = 0 := by
            rw [hL3]; omega
          simp only [hidx, List.getElem_cons_zero]; exact hb1
        · by_cases c4 : i = b.val
          · subst c4
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hidx : b.val - ((List.ofFn x).take a.val ++ ((List.ofFn x).drop (a.val + 1)).take (b.val - a.val - 1)).length = 1 := by
              rw [hL3]; omega
            simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]; exact hb2
          · rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_ofFn]
            congr 1; apply Fin.ext; dsimp; rw [hL4]; omega

/-- Characterization of when `delInsOutList x a b b1 b2 = List.ofFn x` for `b < a`. -/
lemma delInsOutList_eq_self_gt_iff {n : ℕ} (x : Fin n → Bool) (a b : Fin n)
    (hba : b.val < a.val) (b1 b2 : Bool) :
    delInsOutList x a b b1 b2 = List.ofFn x ↔
      (∀ i : ℕ, (hi : i < a.val - b.val - 1) → x ⟨b.val + i + 1, by omega⟩ = x ⟨b.val + i + 2, by omega⟩) ∧
      b1 = x b ∧ b2 = x ⟨b.val + 1, by omega⟩ := by
  rw [delInsOutList_eq_append_gt x a b hba b1 b2, List.ext_getElem_iff]
  have hL1 : ((List.ofFn x).take b.val).length = b.val := by
    rw [List.length_take, List.length_ofFn]; exact Nat.min_eq_left (Nat.le_of_lt b.isLt)
  have hL2 : ((List.ofFn x).take b.val ++ [b1, b2]).length = b.val + 2 := by
    rw [List.length_append, hL1]; simp
  have hL3 : (((List.ofFn x).drop (b.val + 1)).take (a.val - b.val - 1)).length = a.val - b.val - 1 := by
    rw [List.length_take, List.length_drop, List.length_ofFn]; omega
  have hL4 : ((List.ofFn x).take b.val ++ [b1, b2] ++
      ((List.ofFn x).drop (b.val + 1)).take (a.val - b.val - 1)).length = a.val + 1 := by
    rw [List.length_append, hL2, hL3]; omega
  have hlen : ((List.ofFn x).take b.val ++ [b1, b2] ++
      ((List.ofFn x).drop (b.val + 1)).take (a.val - b.val - 1) ++
      (List.ofFn x).drop (a.val + 1)).length = n := by
    rw [List.length_append, hL4, List.length_drop, List.length_ofFn]; omega
  simp only [hlen, List.length_ofFn, true_and]
  constructor
  · intro hall
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · have hget := hall (b.val + i + 2) (by omega) (by omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
          List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn] at hget
      have hidx : b.val + 1 + (b.val + i + 2 - ((List.ofFn x).take b.val ++ [b1, b2]).length) = b.val + i + 1 := by
        rw [hL2]; omega
      convert hget using 2
      exact Fin.ext hidx.symm
    · have hget := hall b.val b.isLt b.isLt
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_right (by omega), List.getElem_ofFn] at hget
      have hidx : b.val - ((List.ofFn x).take b.val).length = 0 := by rw [hL1]; omega
      simpa [hidx] using hget
    · have hget := hall (b.val + 1) (by omega) (by omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_right (by omega), List.getElem_ofFn] at hget
      have hidx : b.val + 1 - ((List.ofFn x).take b.val).length = 1 := by rw [hL1]; omega
      simpa [hidx] using hget
  · rintro ⟨hmid, hb1, hb2⟩ i hi _
    rw [List.getElem_ofFn]
    by_cases c1 : i < b.val
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
    · by_cases c2 : i = b.val
      · subst c2
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)]
        have hidx : b.val - ((List.ofFn x).take b.val).length = 0 := by rw [hL1]; omega
        simpa [hidx] using hb1
      · by_cases c3 : i = b.val + 1
        · subst c3
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_append_right (by omega)]
          have hidx : b.val + 1 - ((List.ofFn x).take b.val).length = 1 := by rw [hL1]; omega
          simpa [hidx] using hb2
        · by_cases c4 : i < a.val + 1
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                List.getElem_take, List.getElem_drop, List.getElem_ofFn]
            have h := hmid (i - b.val - 2) (by omega)
            have h1 : b.val + 1 + (i - ((List.ofFn x).take b.val ++ [b1, b2]).length) = b.val + (i - b.val - 2) + 1 := by
              rw [hL2]; omega
            have h2 : b.val + (i - b.val - 2) + 2 = i := by omega
            convert h using 2
            · exact Fin.ext h1
            · exact Fin.ext h2.symm
          · rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_ofFn]
            congr 1; apply Fin.ext; dsimp; rw [hL4]; omega

/-- Probability under `X ~ U_n` that `X_s = X_{s+1} = ... = X_{s+k}` is `2^{-k}`. -/
private lemma uniform_const_interval_prob {n : ℕ} (s k : ℕ) (hsk : s + k < n) :
    (∑ x : Fin n → Bool,
      if (∀ i : ℕ, (hi : i < k) → x ⟨s + i + 1, by omega⟩ = x ⟨s + i, by omega⟩)
      then (1 / 2 : ℝ) ^ n else 0) = (1 / 2 : ℝ) ^ k := by
  -- Use `delEquiv n ⟨s, by omega⟩`: the condition is `delRightBits x ⟨s, _⟩ i = false` for `i < k`,
  -- i.e. `k ≤ zeroPrefix (delRightBits x ⟨s, _⟩)`!
  set j : Fin n := ⟨s, by omega⟩
  have hiff : ∀ x : Fin n → Bool,
      (∀ i : ℕ, (hi : i < k) → x ⟨s + i + 1, by omega⟩ = x ⟨s + i, by omega⟩) ↔
      k ≤ zeroPrefix (delRightBits x j) := by
    intro x
    rw [lt_zeroPrefix_iff]
    constructor
    · intro hall
      refine ⟨by dsimp [j]; omega, fun r hr => ?_⟩
      simp only [delRightBits, j]
      have h := hall r.val hr
      have h1 : s + 1 + r.val = s + r.val + 1 := by omega
      have hx : x ⟨s + 1 + r.val, by omega⟩ = x ⟨s + r.val, by omega⟩ := by simpa [h1] using h
      rw [hx]; cases x ⟨s + r.val, by omega⟩ <;> rfl
    · rintro ⟨_, hall⟩ i hi
      have hbit := hall ⟨i, by dsimp [j]; omega⟩ (by dsimp; exact hi)
      simp only [delRightBits, j] at hbit
      have h1 : s + 1 + i = s + i + 1 := by omega
      have h2 : x ⟨s + 1 + i, by omega⟩ = x ⟨s + i, by omega⟩ := by
        revert hbit; cases x ⟨s + 1 + i, by omega⟩ <;> cases x ⟨s + i, by omega⟩ <;> decide
      simpa [h1] using h2
  have h1 : (∑ x : Fin n → Bool,
        if (∀ i : ℕ, (hi : i < k) → x ⟨s + i + 1, by omega⟩ = x ⟨s + i, by omega⟩)
        then (1 / 2 : ℝ) ^ n else 0) =
      ∑ x : Fin n → Bool, if k ≤ zeroPrefix (delRightBits x j) then (1 / 2 : ℝ) ^ n else 0 :=
    Finset.sum_congr rfl (fun x _ => by simp [hiff x])
  rw [h1]
  rw [Fintype.sum_equiv (delEquiv n j) _
    (fun q : Bool × (Fin j.val → Bool) × (Fin (n - 1 - j.val) → Bool) =>
      if k ≤ zeroPrefix q.2.2 then (1 / 2 : ℝ) ^ n else 0)
    (fun x => by simp [delEquiv])]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type]
  have hpow : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j.val * (1 / 2 : ℝ) ^ (n - 1 - j.val) := by
    rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; dsimp [j]; omega
  have hinner : ∑ uR : Fin (n - 1 - j.val) → Bool,
      (if k ≤ zeroPrefix uR then (1 / 2 : ℝ) ^ (n - 1 - j.val) else 0) = (1 / 2 : ℝ) ^ k := by
    rw [← truncGeom_tail (n - 1 - j.val) k (by dsimp [j]; omega)]
    simp_rw [← zeroPrefix_count]
    have hpull : ∀ r : Fin (n - 1 - j.val + 1),
        (if k ≤ r.val then ∑ uR : Fin (n - 1 - j.val) → Bool,
          if zeroPrefix uR = r.val then (1 / 2 : ℝ) ^ (n - 1 - j.val) else 0 else 0) =
        ∑ uR : Fin (n - 1 - j.val) → Bool,
          if k ≤ r.val ∧ zeroPrefix uR = r.val then (1 / 2 : ℝ) ^ (n - 1 - j.val) else 0 := by
      intro r; split_ifs with hr
      · refine Finset.sum_congr rfl (fun uR _ => by simp [hr])
      · symm; refine Finset.sum_eq_zero (fun uR _ => by simp [hr])
    simp_rw [hpull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun uR _ => ?_)
    rw [Finset.sum_eq_single ⟨zeroPrefix uR, Nat.lt_succ_of_le (zeroPrefix_le uR)⟩]
    · simp
    · intro r _ hr
      have hne : zeroPrefix uR ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfac : ∀ uL : Fin j.val → Bool,
      (∑ uR : Fin (n - 1 - j.val) → Bool, if k ≤ zeroPrefix uR then (1 / 2 : ℝ) ^ n else 0) =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j.val * (1 / 2 : ℝ) ^ k := by
    intro uL
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun uR _ => ?_)
    split_ifs <;> [rw [hpow]; ring]
  have hsumL : (∑ uL : Fin j.val → Bool, ∑ uR : Fin (n - 1 - j.val) → Bool,
        if k ≤ zeroPrefix uR then (1 / 2 : ℝ) ^ n else 0) =
      (2 : ℝ) ^ j.val * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j.val * (1 / 2 : ℝ) ^ k) := by
    rw [Finset.sum_congr rfl (fun uL _ => hfac uL)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsumL]
  have h2pow : (2 : ℝ) ^ j.val * (1 / 2 : ℝ) ^ j.val = 1 := by
    rw [← mul_pow]; norm_num
  have hcalc : (2 : ℝ) ^ j.val * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j.val * (1 / 2 : ℝ) ^ k) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ j.val * (1 / 2 : ℝ) ^ j.val) * (1 / 2 : ℝ) ^ k := by ring
  rw [hcalc, h2pow]; ring

/-- 1-deletion + 1-replacement transition weight `A(x, y)`. -/
noncomputable def A_coeff (n : ℕ) (x y : Fin n → Bool) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n,
    if a ≠ b then
      (1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x a b r.1 r.2 = List.ofFn y then 1 else 0
    else 0

/-- Total off-diagonal weight `b(x) = ∑_{y ≠ x} A(x, y)`. -/
noncomputable def b_func (n : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool, if y ≠ x then A_coeff n x y else 0

lemma A_coeff_nonneg (n : ℕ) (x y : Fin n → Bool) : 0 ≤ A_coeff n x y := by
  unfold A_coeff
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
  split_ifs
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg (fun r _ => by split_ifs <;> norm_num))
  · exact le_rfl

lemma sum_A_coeff (n : ℕ) (x : Fin n → Bool) :
    ∑ y : Fin n → Bool, A_coeff n x y = (n : ℝ) * ((n : ℝ) - 1) := by
  unfold A_coeff
  rw [Finset.sum_comm]
  trans ∑ a : Fin n, ∑ b : Fin n, if a ≠ b then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hab : a ≠ b
    · have hite : ∀ y : Fin n → Bool,
          (if a ≠ b then (1 / 4 : ℝ) * ∑ r : Bool × Bool,
            if delInsOutList x a b r.1 r.2 = List.ofFn y then 1 else 0 else 0) =
          (1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x a b r.1 r.2 = List.ofFn y then 1 else 0 :=
        fun _ => if_pos hab
      rw [Finset.sum_congr rfl (fun y _ => hite y), if_pos hab, ← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∀ r : Bool × Bool,
          (∑ y : Fin n → Bool, if delInsOutList x a b r.1 r.2 = List.ofFn y then (1 : ℝ) else 0) = 1 := by
        intro r
        let y0 : Fin n → Bool := fun i =>
          (delInsOutList x a b r.1 r.2)[i.val]'(by rw [delInsOutList_length x a b hab]; exact i.isLt)
        rw [Finset.sum_eq_single y0]
        · have hy0 : delInsOutList x a b r.1 r.2 = List.ofFn y0 := by
            rw [List.ext_getElem_iff]
            refine ⟨by rw [delInsOutList_length x a b hab, List.length_ofFn], fun i hi _ => ?_⟩
            rw [delInsOutList_length x a b hab] at hi
            simp [y0]
          simp [hy0]
        · intro y _ hy
          have hne : delInsOutList x a b r.1 r.2 ≠ List.ofFn y := by
            intro heq; apply hy; ext i
            have := congrArg (fun l => l[i.val]?) heq
            rw [List.getElem?_eq_getElem (by rw [delInsOutList_length x a b hab]; exact i.isLt),
                List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), Option.some.injEq,
                List.getElem_ofFn] at this
            exact this.symm
          simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
      norm_num
    · simp [hab]
  · have hinner : ∀ a : Fin n, (∑ b : Fin n, if a ≠ b then (1 : ℝ) else 0) = (n : ℝ) - 1 := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have h1 : ∑ b ∈ Finset.univ.erase a, (if a ≠ b then (1 : ℝ) else 0) =
          ((Finset.univ.erase a).card : ℝ) := by
        trans ∑ _ ∈ Finset.univ.erase a, (1 : ℝ)
        · refine Finset.sum_congr rfl (fun b hb => by simp [Ne.symm (Finset.mem_erase.mp hb).1])
        · simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      cases n with
      | zero => exact a.elim0
      | succ m => push_cast; ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma b_func_eq_sub (n : ℕ) (x : Fin n → Bool) :
    b_func n x = (n : ℝ) * ((n : ℝ) - 1) - A_coeff n x x := by
  have h := sum_A_coeff n x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h
  have hb : b_func n x = ∑ y ∈ Finset.univ.erase x, A_coeff n x y := by
    unfold b_func
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl (fun y hy => by simp [(Finset.mem_erase.mp hy).1])
  linarith

private lemma sum_weighted_geom (n : ℕ) (hn : 1 ≤ n) :
    2 * ∑ r ∈ Finset.Icc 1 (n - 1), ((n - r : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r + 1) =
      (n : ℝ) - 2 + (2 : ℝ) ^ (1 - (n : ℤ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp; norm_num
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    -- Better: split `((m + 1 - r) : ℝ) = ((m - r) : ℝ) + 1` on `Icc 1 (m - 1)` plus `r = m`!
    rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert hnotmem]
    have hterm : ∑ r ∈ Finset.Icc 1 (m - 1), ((m + 1 - r : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r + 1) =
        (∑ r ∈ Finset.Icc 1 (m - 1), ((m - r : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r + 1)) +
        ∑ r ∈ Finset.Icc 1 (m - 1), (1 / 2 : ℝ) ^ (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hrm : r ≤ m := by have := (Finset.mem_Icc.mp hr).2; omega
      have hcast : ((m + 1 - r : ℕ) : ℝ) = ((m - r : ℕ) : ℝ) + 1 := by
        have : m + 1 - r = (m - r) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hcast]; ring
    rw [hterm]
    have hgeom : 2 * (∑ r ∈ Finset.Icc 1 (m - 1), (1 / 2 : ℝ) ^ (r + 1) + (1 / 2 : ℝ) ^ (m + 1)) =
        1 - (1 / 2 : ℝ) ^ m := by
      have hfull : ∑ r ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ (r + 1) =
          (∑ r ∈ Finset.Icc 1 (m - 1), (1 / 2 : ℝ) ^ (r + 1)) + (1 / 2 : ℝ) ^ (m + 1) := by
        rw [hsplit, Finset.sum_insert hnotmem, add_comm]
      rw [← hfull]
      -- `∑_{r=1}^m (1/2)^{r+1} = (1/2) * (1 - (1/2)^m)`
      have hreidx : ∑ r ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ (r + 1) =
          (1 / 4 : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun r => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
        · intro r1 hr1 r2 hr2 h; dsimp only at h
          rw [Finset.mem_coe, Finset.mem_Icc] at hr1 hr2; omega
        · intro k hk; rw [Finset.mem_coe, Finset.mem_range] at hk
          refine ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
          dsimp only; omega
        · intro r hr; rw [Finset.mem_Icc] at hr
          have : r + 1 = (r - 1) + 2 := by omega
          rw [this, pow_add]; ring
      rw [hreidx, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      ring
    have hzpow1 : (2 : ℝ) ^ (1 - (m : ℤ)) = 2 * (1 / 2 : ℝ) ^ m := by
      have : (1 - (m : ℤ)) = 1 + (-(m : ℤ)) := by ring
      rw [this, zpow_add₀ (by norm_num), zpow_one, zpow_neg, zpow_natCast, one_div, inv_pow]
    have hzpow2 : (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ m := by
      have : (1 - ((m + 1 : ℕ) : ℤ)) = -(m : ℤ) := by push_cast; ring
      rw [this, zpow_neg, zpow_natCast, one_div, inv_pow]
    have h1 : ((m + 1 - m : ℕ) : ℝ) = 1 := by norm_num
    rw [h1, one_mul, hzpow2]
    rw [hzpow1] at ih
    push_cast
    linarith

/-- Theorem 1 (exact expectation of `b(X)`): `E_{U_n}[b(X)] = B_n = n^2 - 2n + 2 - 2^{1-n}`. -/
theorem expected_b_func_uniform (n : ℕ) (hn : 1 ≤ n) :
    (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * b_func n x) = B_n n := by
  have hsub : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * b_func n x) =
      (∑ _ : Fin n → Bool, (1 / 2 : ℝ) ^ n * ((n : ℝ) * ((n : ℝ) - 1))) -
      ∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * A_coeff n x x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => by rw [b_func_eq_sub]; ring)
  rw [hsub]
  have h1 : (∑ _ : Fin n → Bool, (1 / 2 : ℝ) ^ n * ((n : ℝ) * ((n : ℝ) - 1))) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * ((n : ℝ) * ((n : ℝ) - 1)))
        = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * ((n : ℝ) * ((n : ℝ) - 1)) := by ring
      _ = (n : ℝ) * ((n : ℝ) - 1) := by rw [h2, one_mul]
  rw [h1]
  -- Evaluate `∑ x, (1/2)^n * A_coeff n x x`
  have hdiag : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * A_coeff n x x) =
      (n : ℝ) - 2 + (2 : ℝ) ^ (1 - (n : ℤ)) := by
    unfold A_coeff
    have hpull1 : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * ∑ a : Fin n, ∑ b : Fin n,
          if a ≠ b then (1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x a b r.1 r.2 = List.ofFn x then 1 else 0 else 0) =
        ∑ a : Fin n, ∑ x : Fin n → Bool, ∑ b : Fin n, (1 / 2 : ℝ) ^ n *
          if a ≠ b then (1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x a b r.1 r.2 = List.ofFn x then 1 else 0 else 0 := by
      have h0 : ∀ x : Fin n → Bool,
          (1 / 2 : ℝ) ^ n * (∑ a : Fin n, ∑ b : Fin n,
            if a ≠ b then (1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x a b r.1 r.2 = List.ofFn x then 1 else 0 else 0) =
          ∑ a : Fin n, ∑ b : Fin n, (1 / 2 : ℝ) ^ n *
            if a ≠ b then (1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x a b r.1 r.2 = List.ofFn x then 1 else 0 else 0 := by
        intro x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => Finset.mul_sum _ _ _)
      rw [Finset.sum_congr rfl (fun x _ => h0 x), Finset.sum_comm]
    rw [hpull1]
    have hpair : ∀ a : Fin n,
        (∑ x : Fin n → Bool, ∑ b : Fin n, (1 / 2 : ℝ) ^ n *
          if a ≠ b then (1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x a b r.1 r.2 = List.ofFn x then 1 else 0 else 0) =
        ∑ b : Fin n, if a ≠ b then (1 / 2 : ℝ) ^ (Int.natAbs ((b.val : ℤ) - (a.val : ℤ)) + 1) else 0 := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hab : a ≠ b
      · have hite : ∀ x : Fin n → Bool,
            (1 / 2 : ℝ) ^ n * (if a ≠ b then (1 / 4 : ℝ) * ∑ r : Bool × Bool,
              if delInsOutList x a b r.1 r.2 = List.ofFn x then 1 else 0 else 0) =
            (1 / 2 : ℝ) ^ n * ((1 / 4 : ℝ) * ∑ r : Bool × Bool,
              if delInsOutList x a b r.1 r.2 = List.ofFn x then 1 else 0) :=
          fun _ => by rw [if_pos hab]
        rw [Finset.sum_congr rfl (fun x _ => hite x), if_pos hab]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · -- Case `a < b`: distance `r = b - a ≥ 1`
          have hdist : Int.natAbs ((b.val : ℤ) - (a.val : ℤ)) = b.val - a.val := by omega
          rw [hdist]
          have hinner : ∀ x : Fin n → Bool,
              (∑ r : Bool × Bool, if delInsOutList x a b r.1 r.2 = List.ofFn x then (1 : ℝ) else 0) =
              if (∀ i : ℕ, (hi : i < b.val - a.val - 1) → x ⟨a.val + i + 1, by omega⟩ = x ⟨a.val + i, by omega⟩)
              then 1 else 0 := by
            intro x
            simp_rw [delInsOutList_eq_self_lt_iff x a b hlt]
            by_cases hmid : ∀ i : ℕ, (hi : i < b.val - a.val - 1) → x ⟨a.val + i + 1, by omega⟩ = x ⟨a.val + i, by omega⟩
            · rw [if_pos hmid]
              rw [Finset.sum_eq_single (x ⟨b.val - 1, by omega⟩, x b)]
              · exact if_pos ⟨hmid, rfl, rfl⟩
              · intro r _ hr
                have hne : ¬ ((∀ i : ℕ, (hi : i < b.val - a.val - 1) → x ⟨a.val + i + 1, by omega⟩ = x ⟨a.val + i, by omega⟩) ∧
                    r.1 = x ⟨b.val - 1, by omega⟩ ∧ r.2 = x b) := fun h => hr (Prod.ext h.2.1 h.2.2)
                exact if_neg hne
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [if_neg hmid]
              refine Finset.sum_eq_zero (fun r _ => if_neg (fun h => hmid h.1))
          simp_rw [hinner]
          have hpull : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * ((1 / 4 : ℝ) *
                if (∀ i : ℕ, (hi : i < b.val - a.val - 1) → x ⟨a.val + i + 1, by omega⟩ = x ⟨a.val + i, by omega⟩)
                then (1 : ℝ) else 0)) =
              (1 / 4 : ℝ) * ∑ x : Fin n → Bool,
                if (∀ i : ℕ, (hi : i < b.val - a.val - 1) → x ⟨a.val + i + 1, by omega⟩ = x ⟨a.val + i, by omega⟩)
                then (1 / 2 : ℝ) ^ n else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring)
          rw [hpull, uniform_const_interval_prob a.val (b.val - a.val - 1) (by omega)]
          have hexp : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (b.val - a.val - 1) = (1 / 2 : ℝ) ^ (b.val - a.val + 1) := by
            have : b.val - a.val + 1 = (b.val - a.val - 1) + 2 := by omega
            rw [this, pow_add]; ring
          exact hexp
        · -- Case `b < a`: distance `r = a - b ≥ 1`
          have hdist : Int.natAbs ((b.val : ℤ) - (a.val : ℤ)) = a.val - b.val := by omega
          rw [hdist]
          have hinner : ∀ x : Fin n → Bool,
              (∑ r : Bool × Bool, if delInsOutList x a b r.1 r.2 = List.ofFn x then (1 : ℝ) else 0) =
              if (∀ i : ℕ, (hi : i < a.val - b.val - 1) → x ⟨b.val + 1 + i + 1, by omega⟩ = x ⟨b.val + 1 + i, by omega⟩)
              then 1 else 0 := by
            intro x
            simp_rw [delInsOutList_eq_self_gt_iff x a b hgt]
            have heqv : (∀ i : ℕ, (hi : i < a.val - b.val - 1) → x ⟨b.val + i + 1, by omega⟩ = x ⟨b.val + i + 2, by omega⟩) ↔
                (∀ i : ℕ, (hi : i < a.val - b.val - 1) → x ⟨b.val + 1 + i + 1, by omega⟩ = x ⟨b.val + 1 + i, by omega⟩) := by
              constructor <;> intro h i hi
              · have h0 := (h i hi).symm
                have ha : b.val + i + 2 = b.val + 1 + i + 1 := by omega
                have hb : b.val + i + 1 = b.val + 1 + i := by omega
                simpa [ha, hb] using h0
              · have h0 := (h i hi).symm
                have ha : b.val + 1 + i + 1 = b.val + i + 2 := by omega
                have hb : b.val + 1 + i = b.val + i + 1 := by omega
                simpa [ha, hb] using h0
            by_cases hmid : ∀ i : ℕ, (hi : i < a.val - b.val - 1) → x ⟨b.val + 1 + i + 1, by omega⟩ = x ⟨b.val + 1 + i, by omega⟩
            · rw [if_pos hmid]
              have hmid' := heqv.mpr hmid
              rw [Finset.sum_eq_single (x b, x ⟨b.val + 1, by omega⟩)]
              · exact if_pos ⟨hmid', rfl, rfl⟩
              · intro r _ hr
                have hne : ¬ ((∀ i : ℕ, (hi : i < a.val - b.val - 1) → x ⟨b.val + i + 1, by omega⟩ = x ⟨b.val + i + 2, by omega⟩) ∧
                    r.1 = x b ∧ r.2 = x ⟨b.val + 1, by omega⟩) := fun h => hr (Prod.ext h.2.1 h.2.2)
                exact if_neg hne
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [if_neg hmid]
              have hmid' : ¬ (∀ i : ℕ, (hi : i < a.val - b.val - 1) → x ⟨b.val + i + 1, by omega⟩ = x ⟨b.val + i + 2, by omega⟩) :=
                fun h => hmid (heqv.mp h)
              refine Finset.sum_eq_zero (fun r _ => if_neg (fun h => hmid' h.1))
          simp_rw [hinner]
          have hpull : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * ((1 / 4 : ℝ) *
                if (∀ i : ℕ, (hi : i < a.val - b.val - 1) → x ⟨b.val + 1 + i + 1, by omega⟩ = x ⟨b.val + 1 + i, by omega⟩)
                then (1 : ℝ) else 0)) =
              (1 / 4 : ℝ) * ∑ x : Fin n → Bool,
                if (∀ i : ℕ, (hi : i < a.val - b.val - 1) → x ⟨b.val + 1 + i + 1, by omega⟩ = x ⟨b.val + 1 + i, by omega⟩)
                then (1 / 2 : ℝ) ^ n else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring)
          rw [hpull, uniform_const_interval_prob (b.val + 1) (a.val - b.val - 1) (by omega)]
          have hexp : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (a.val - b.val - 1) = (1 / 2 : ℝ) ^ (a.val - b.val + 1) := by
            have : a.val - b.val + 1 = (a.val - b.val - 1) + 2 := by omega
            rw [this, pow_add]; ring
          exact hexp
      · simp [hab]
    rw [Finset.sum_congr rfl (fun a _ => hpair a)]
    -- Group ordered pairs `(a, b)` with `a ≠ b` by distance `r = |b - a| ∈ Icc 1 (n - 1)`
    rw [← sum_weighted_geom n hn, Finset.mul_sum]
    have hgroup : (∑ a : Fin n, ∑ b : Fin n,
          if a ≠ b then (1 / 2 : ℝ) ^ (Int.natAbs ((b.val : ℤ) - (a.val : ℤ)) + 1) else 0) =
        ∑ r ∈ Finset.Icc 1 (n - 1), ∑ p : Fin n × Fin n,
          if Int.natAbs ((p.2.val : ℤ) - (p.1.val : ℤ)) = r then (1 / 2 : ℝ) ^ (r + 1) else 0 := by
      have hprod : (∑ a : Fin n, ∑ b : Fin n,
            if a ≠ b then (1 / 2 : ℝ) ^ (Int.natAbs ((b.val : ℤ) - (a.val : ℤ)) + 1) else 0) =
          ∑ p : Fin n × Fin n,
            if p.1 ≠ p.2 then (1 / 2 : ℝ) ^ (Int.natAbs ((p.2.val : ℤ) - (p.1.val : ℤ)) + 1) else 0 :=
        (Fintype.sum_prod_type (fun p : Fin n × Fin n =>
          if p.1 ≠ p.2 then (1 / 2 : ℝ) ^ (Int.natAbs ((p.2.val : ℤ) - (p.1.val : ℤ)) + 1) else 0)).symm
      rw [hprod, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases hab : p.1 ≠ p.2
      · rw [if_pos hab]
        have hr_mem : Int.natAbs ((p.2.val : ℤ) - (p.1.val : ℤ)) ∈ Finset.Icc 1 (n - 1) := by
          rw [Finset.mem_Icc]
          have hne : p.1.val ≠ p.2.val := Fin.val_ne_of_ne hab
          have := p.1.isLt; have := p.2.isLt; omega
        rw [Finset.sum_eq_single (Int.natAbs ((p.2.val : ℤ) - (p.1.val : ℤ)))]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd hr_mem h
      · rw [if_neg hab]
        symm
        refine Finset.sum_eq_zero (fun r hr => ?_)
        rw [Finset.mem_Icc] at hr
        have hzero : Int.natAbs ((p.2.val : ℤ) - (p.1.val : ℤ)) = 0 := by
          have : p.1 = p.2 := not_not.mp hab
          rw [this]; simp
        have hne : Int.natAbs ((p.2.val : ℤ) - (p.1.val : ℤ)) ≠ r := by omega
        simp [hne]
    rw [hgroup]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    -- Count pairs `(a, b)` with `|b - a| = r`: `n - r` with `b = a + r` and `n - r` with `a = b + r`
    have hcard : (Finset.univ.filter (fun p : Fin n × Fin n => Int.natAbs ((p.2.val : ℤ) - (p.1.val : ℤ)) = r)).card =
        2 * (n - r) := by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrn : r ≤ n - 1 := (Finset.mem_Icc.mp hr).2
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = p.1.val + r))
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = p.2.val + r)) := by
        rw [Finset.disjoint_filter]
        intro p _ h1 h2; omega
      have hunion : Finset.univ.filter (fun p : Fin n × Fin n => Int.natAbs ((p.2.val : ℤ) - (p.1.val : ℤ)) = r) =
          (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = p.1.val + r)) ∪
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = p.2.val + r)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hc1 : (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = p.1.val + r)).card = n - r := by
        have himg : Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = p.1.val + r) =
            (Finset.range (n - r)).attach.image (fun a =>
              (⟨a.val, by have := Finset.mem_range.mp a.prop; omega⟩,
               ⟨a.val + r, by have := Finset.mem_range.mp a.prop; omega⟩)) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Finset.mem_range, Subtype.exists]
          constructor
          · intro hp
            refine ⟨p.1.val, by have := p.2.isLt; omega, Prod.ext rfl (Fin.ext hp.symm)⟩
          · rintro ⟨a, ha, hp⟩; rw [← hp]
        rw [himg, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro x y h; exact Subtype.ext (congrArg (fun p : Fin n × Fin n => p.1.val) h)
      have hc2 : (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = p.2.val + r)).card = n - r := by
        have himg : Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = p.2.val + r) =
            (Finset.range (n - r)).attach.image (fun b =>
              (⟨b.val + r, by have := Finset.mem_range.mp b.prop; omega⟩,
               ⟨b.val, by have := Finset.mem_range.mp b.prop; omega⟩)) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Finset.mem_range, Subtype.exists]
          constructor
          · intro hp
            refine ⟨p.2.val, by have := p.1.isLt; omega, Prod.ext (Fin.ext hp.symm) rfl⟩
          · rintro ⟨b, hb, hp⟩; rw [← hp]
        rw [himg, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro x y h; exact Subtype.ext (congrArg (fun p : Fin n × Fin n => p.2.val) h)
      rw [hc1, hc2]; omega
    rw [hcard]; push_cast; ring
  rw [hdiag]
  unfold B_n; ring

/-! ## Single-edit channels `D_n(P)` and `R_n(P)` -/

/-- Exact single-deletion channel (uniform hidden deletion position `J ∈ Fin n`). -/
noncomputable def delChannel (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) : ProbDist (Fin (n - 1) → Bool) where
  pmf y := (1 / (n : ℝ)) * ∑ j : Fin n, if delOutList x j = List.ofFn y then 1 else 0
  nonneg y := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num))
  sum_one := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ j : Fin n,
        (∑ y : Fin (n - 1) → Bool, if delOutList x j = List.ofFn y then (1 : ℝ) else 0) = 1 := by
      intro j
      let y0 : Fin (n - 1) → Bool := fun i =>
        (delOutList x j)[i.val]'(by rw [delOutList_length]; exact i.isLt)
      rw [Finset.sum_eq_single y0]
      · have hy0 : delOutList x j = List.ofFn y0 := by
          rw [List.ext_getElem_iff]
          refine ⟨by rw [delOutList_length, List.length_ofFn], fun i hi _ => ?_⟩
          rw [delOutList_length] at hi; simp [y0]
        simp [hy0]
      · intro y _ hy
        have hne : delOutList x j ≠ List.ofFn y := by
          intro heq; apply hy; ext i
          have := congrArg (fun l => l[i.val]?) heq
          rw [List.getElem?_eq_getElem (by rw [delOutList_length]; exact i.isLt),
              List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), Option.some.injEq,
              List.getElem_ofFn] at this
          exact this.symm
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    field_simp

/-- Exact single-replacement channel (uniform hidden position `J ∈ Fin n` and fair pair). -/
noncomputable def insChannel (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) : ProbDist (Fin (n + 1) → Bool) where
  pmf y := (1 / (4 * (n : ℝ))) * ∑ j : Fin n, ∑ r : Bool × Bool,
    if insOutList x j r.1 r.2 = List.ofFn y then 1 else 0
  nonneg y := by
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun r _ => by split_ifs <;> norm_num)))
  sum_one := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ j : Fin n,
        (∑ y : Fin (n + 1) → Bool, ∑ r : Bool × Bool,
          if insOutList x j r.1 r.2 = List.ofFn y then (1 : ℝ) else 0) = 4 := by
      intro j
      rw [Finset.sum_comm]
      have h1 : ∀ r : Bool × Bool,
          (∑ y : Fin (n + 1) → Bool, if insOutList x j r.1 r.2 = List.ofFn y then (1 : ℝ) else 0) = 1 := by
        intro r
        let y0 : Fin (n + 1) → Bool := fun i =>
          (insOutList x j r.1 r.2)[i.val]'(by rw [insOutList_length]; exact i.isLt)
        rw [Finset.sum_eq_single y0]
        · have hy0 : insOutList x j r.1 r.2 = List.ofFn y0 := by
            rw [List.ext_getElem_iff]
            refine ⟨by rw [insOutList_length, List.length_ofFn], fun i hi _ => ?_⟩
            rw [insOutList_length] at hi
            rw [List.getElem_ofFn]
          simp only [hy0, ↓reduceIte]
        · intro y _ hy
          have hne : insOutList x j r.1 r.2 ≠ List.ofFn y := by
            intro heq; apply hy; ext i
            have := congrArg (fun l => l[i.val]?) heq
            rw [List.getElem?_eq_getElem (by rw [insOutList_length]; exact i.isLt),
                List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), Option.some.injEq,
                List.getElem_ofFn] at this
            exact this.symm
          simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
      norm_num
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    field_simp

/-- Joint distribution from input law `P` and channel `W`. -/
noncomputable def channelJointDist {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : α → ProbDist β) : ProbDist (α × β) where
  pmf p := P.pmf p.1 * (W p.1).pmf p.2
  nonneg p := mul_nonneg (P.nonneg p.1) ((W p.1).nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (W _).sum_one, mul_one]
    exact P.sum_one

/-- Mutual information `D_n(P)` of the single-deletion channel. -/
noncomputable def D_n (n : ℕ) (hn : 0 < n) (P : ProbDist (Fin n → Bool)) : ℝ :=
  mutualInfo (channelJointDist P (delChannel n hn))

/-- Mutual information `R_n(P)` of the single-replacement channel. -/
noncomputable def R_n (n : ℕ) (hn : 0 < n) (P : ProbDist (Fin n → Bool)) : ℝ :=
  mutualInfo (channelJointDist P (insChannel n hn))

private lemma pd_ext {α : Type*} [Fintype α] {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) :
    P = Q := by
  cases P; cases Q; simp only [ProbDist.mk.injEq]; exact funext h

private lemma entropy_nonneg {α : Type*} [Fintype α] (P : ProbDist α) : 0 ≤ shannonEntropy P := by
  exact shannonEntropy_nonneg P

private lemma shannonEntropy_eq_neg_sum {α : Type*} [Fintype α] (P : ProbDist α) :
    shannonEntropy P = -∑ a : α, P.pmf a * Real.logb 2 (P.pmf a) := by
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold negPLogP
  split_ifs with h
  · have ha0 : P.pmf a = 0 := le_antisymm h (P.nonneg a)
    simp [ha0]
  · rw [log2_eq_logb]; ring

lemma channelJointDist_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : α → ProbDist β) :
    (channelJointDist P W).fst = P := by
  apply pd_ext; intro a
  simp [ProbDist.fst, channelJointDist, ← Finset.mul_sum, (W a).sum_one]

lemma mutualInfo_channelJoint {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : α → ProbDist β) :
    mutualInfo (channelJointDist P W) =
      shannonEntropy (channelJointDist P W).snd - ∑ a : α, P.pmf a * shannonEntropy (W a) := by
  unfold mutualInfo
  rw [channelJointDist_fst]
  have hHXY : shannonEntropy (channelJointDist P W) =
      shannonEntropy P + ∑ a : α, P.pmf a * shannonEntropy (W a) := by
    simp_rw [shannonEntropy_eq_neg_sum]
    rw [Fintype.sum_prod_type]
    simp_rw [channelJointDist, mul_neg, Finset.sum_neg_distrib, ← neg_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases ha : P.pmf a = 0
    · simp [ha]
    · have ha_pos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm ha)
      have hterm : ∀ b : β,
          P.pmf a * (W a).pmf b * Real.logb 2 (P.pmf a * (W a).pmf b) =
          P.pmf a * (W a).pmf b * Real.logb 2 (P.pmf a) +
          P.pmf a * ((W a).pmf b * Real.logb 2 ((W a).pmf b)) := by
        intro b
        by_cases hb : (W a).pmf b = 0
        · simp [hb]
        · have hb_pos : 0 < (W a).pmf b := lt_of_le_of_ne ((W a).nonneg b) (Ne.symm hb)
          rw [Real.logb_mul (ne_of_gt ha_pos) (ne_of_gt hb_pos)]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (W a).sum_one]
      ring
  linarith

/-- Theorem 1 (eq. (12) for deletion): `D_n(U_n) = n - 1 - log2 n + c_n`. -/
theorem D_n_uniform (n : ℕ) (hn : 0 < n) :
    D_n n hn (ProbDist.uniform : ProbDist (Fin n → Bool)) =
      (n : ℝ) - 1 - Real.logb 2 (n : ℝ) + c_n n := by
  unfold D_n
  rw [mutualInfo_channelJoint]
  -- 1. Output marginal under `U_n` is uniform on `Fin (n - 1) → Bool`, so `H(Y) = n - 1`
  have hsnd : (channelJointDist (ProbDist.uniform : ProbDist (Fin n → Bool)) (delChannel n hn)).snd =
      (ProbDist.uniform : ProbDist (Fin (n - 1) → Bool)) := by
    apply pd_ext; intro y
    simp only [ProbDist.snd, channelJointDist, ProbDist.uniform, delChannel,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    -- For each `j : Fin n`, exactly 2 inputs `x` satisfy `delOutList x j = List.ofFn y`!
    have hcount : ∀ j : Fin n,
        (∑ x : Fin n → Bool, if delOutList x j = List.ofFn y then (1 : ℝ) else 0) = 2 := by
      intro j
      -- Bijection `x ↦ (x j, fun i : Fin (n - 1) => if i < j then x i else x (i + 1))`
      let e : (Fin n → Bool) ≃ Bool × (Fin (n - 1) → Bool) :=
        { toFun := fun x => (x j, fun i => if h : i.val < j.val then x ⟨i.val, by omega⟩ else x ⟨i.val + 1, by omega⟩)
          invFun := fun p i =>
            if h1 : i.val < j.val then p.2 ⟨i.val, by omega⟩
            else if h2 : i.val = j.val then p.1
            else p.2 ⟨i.val - 1, by omega⟩
          left_inv := fun x => by
            ext i; dsimp only
            by_cases h1 : i.val < j.val
            · simp [h1]
            · by_cases h2 : i.val = j.val
              · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]; exact congrArg x (Fin.ext h2.symm)
              · simp only [h1, h2, ↓reduceDIte]
                have h3 : ¬ (i.val - 1 < j.val) := by omega
                simp only [h3, ↓reduceDIte]
                exact congrArg x (Fin.ext (by dsimp; omega))
          right_inv := fun ⟨b, z⟩ => by
            refine Prod.ext ?_ ?_
            · dsimp only; simp
            · ext i; dsimp only
              by_cases h1 : i.val < j.val
              · simp [h1]
              · simp only [h1, ↓reduceDIte]
                have h2 : ¬ (i.val + 1 < j.val) := by omega
                have h3 : ¬ (i.val + 1 = j.val) := by omega
                simp [h2, h3] }
      have heq_iff : ∀ x : Fin n → Bool, delOutList x j = List.ofFn y ↔ (e x).2 = y := by
        intro x
        rw [List.ext_getElem_iff]
        simp only [delOutList_length, List.length_ofFn, true_and, funext_iff]
        constructor
        · intro h i
          have hget := h i.val i.isLt i.isLt
          rw [delOutList_getElem x j i.val i.isLt, List.getElem_ofFn] at hget
          exact hget
        · intro h i hi _
          rw [delOutList_getElem x j i hi, List.getElem_ofFn]
          exact h ⟨i, hi⟩
      rw [Fintype.sum_equiv e _ (fun p : Bool × (Fin (n - 1) → Bool) => if p.2 = y then (1 : ℝ) else 0)
        (fun x => by simp [heq_iff x])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp; norm_num
    simp_rw [hcount, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      cases n with | zero => omega | succ m => simp [pow_succ]
    rw [hpow]; field_simp
  rw [hsnd]
  have hHY : shannonEntropy (ProbDist.uniform : ProbDist (Fin (n - 1) → Bool)) = (n : ℝ) - 1 := by
    rw [shannonEntropy_eq_neg_sum]
    simp only [ProbDist.uniform, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, one_div]
    rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    have hpos : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    cases n with | zero => omega | succ m => push_cast; field_simp; ring
  rw [hHY]
  -- 2. Conditional entropy `∑ x, (1/2)^n * H(delChannel x) = log2 n - c_n`
  have hcond : (∑ x : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x *
        shannonEntropy (delChannel n hn x)) = Real.logb 2 (n : ℝ) - c_n n := by
    have hHx : ∀ x : Fin n → Bool,
        shannonEntropy (delChannel n hn x) =
          Real.logb 2 (n : ℝ) - (1 / (n : ℝ)) * ∑ j : Fin n, Real.logb 2 (M_D n x j : ℝ) := by
      intro x
      rw [shannonEntropy_eq_neg_sum]
      -- Group `y` by the compatible deletion positions: for each `j`, `delChannel x (delOut x j) = M_D n x j / n`!
      have hterm : ∀ y : Fin (n - 1) → Bool,
          (delChannel n hn x).pmf y * Real.logb 2 ((delChannel n hn x).pmf y) =
          (1 / (n : ℝ)) * ∑ j : Fin n,
            if delOutList x j = List.ofFn y then Real.logb 2 ((M_D n x j : ℝ) / (n : ℝ)) else 0 := by
        intro y
        by_cases hex : ∃ j0 : Fin n, delOutList x j0 = List.ofFn y
        · rcases hex with ⟨j0, hj0⟩
          have hpmf : (delChannel n hn x).pmf y = (M_D n x j0 : ℝ) / (n : ℝ) := by
            simp only [delChannel, M_D, delCompat, ← hj0]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
          rw [hpmf]
          have hsum : (∑ j : Fin n, if delOutList x j = List.ofFn y then
                Real.logb 2 ((M_D n x j : ℝ) / (n : ℝ)) else 0) =
              (M_D n x j0 : ℝ) * Real.logb 2 ((M_D n x j0 : ℝ) / (n : ℝ)) := by
            have hconst : ∀ j : Fin n,
                (if delOutList x j = List.ofFn y then Real.logb 2 ((M_D n x j : ℝ) / (n : ℝ)) else 0) =
                if delOutList x j = delOutList x j0 then Real.logb 2 ((M_D n x j0 : ℝ) / (n : ℝ)) else 0 := by
              intro j
              rw [← hj0]
              split_ifs with heq
              · have hMD : M_D n x j = M_D n x j0 := by
                  simp only [M_D, delCompat]; congr 1; ext k; simp [heq]
                rw [hMD]
              · rfl
            simp_rw [hconst, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rfl
          rw [hsum]; ring
        · push Not at hex
          have hpmf : (delChannel n hn x).pmf y = 0 := by
            simp only [delChannel]
            rw [Finset.sum_eq_zero (fun j _ => by simp only [hex j, ↓reduceIte]), mul_zero]
          rw [hpmf, zero_mul, Finset.sum_eq_zero (fun j _ => by simp only [hex j, ↓reduceIte]), mul_zero]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin n,
          (∑ y : Fin (n - 1) → Bool,
            if delOutList x j = List.ofFn y then Real.logb 2 ((M_D n x j : ℝ) / (n : ℝ)) else 0) =
          Real.logb 2 (M_D n x j : ℝ) - Real.logb 2 (n : ℝ) := by
        intro j
        let y0 : Fin (n - 1) → Bool := fun i =>
          (delOutList x j)[i.val]'(by rw [delOutList_length]; exact i.isLt)
        rw [Finset.sum_eq_single y0]
        · have hy0 : delOutList x j = List.ofFn y0 := by
            rw [List.ext_getElem_iff]
            refine ⟨by rw [delOutList_length, List.length_ofFn], fun i hi _ => ?_⟩
            rw [delOutList_length] at hi; simp [y0]
          simp only [hy0, ↓reduceIte]
          have hMD_pos : (0 : ℝ) < (M_D n x j : ℝ) := by
            have : 0 < M_D n x j := Finset.card_pos.mpr ⟨j, (delCompat_interval x j).1⟩
            exact_mod_cast this
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          exact Real.logb_div (ne_of_gt hMD_pos) (ne_of_gt hn_pos)
        · intro y _ hy
          have hne : delOutList x j ≠ List.ofFn y := by
            intro heq; apply hy; ext i
            have := congrArg (fun l => l[i.val]?) heq
            rw [List.getElem?_eq_getElem (by rw [delOutList_length]; exact i.isLt),
                List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), Option.some.injEq,
                List.getElem_ofFn] at this
            exact this.symm
          simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
      field_simp; ring
    simp_rw [hHx, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x * Real.logb 2 (n : ℝ)) =
        Real.logb 2 (n : ℝ) := by
      rw [← Finset.sum_mul, (ProbDist.uniform : ProbDist (Fin n → Bool)).sum_one, one_mul]
    rw [h1]
    congr 1
    simp only [c_n, Nat.ne_of_gt hn, ↓reduceIte, ProbDist.uniform, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => ?_))
    have h2n : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
    rw [h2n]; ring
  rw [hcond]; ring

/-- Theorem 1 (eq. (12) for replacement): `R_n(U_n) = n - 1 - log2 n + c_n`. -/
theorem R_n_uniform (n : ℕ) (hn : 0 < n) :
    R_n n hn (ProbDist.uniform : ProbDist (Fin n → Bool)) =
      (n : ℝ) - 1 - Real.logb 2 (n : ℝ) + c_n n := by
  unfold R_n
  rw [mutualInfo_channelJoint]
  -- 1. Output marginal under `U_n` is uniform on `Fin (n + 1) → Bool`, so `H(Y) = n + 1`
  have hsnd : (channelJointDist (ProbDist.uniform : ProbDist (Fin n → Bool)) (insChannel n hn)).snd =
      (ProbDist.uniform : ProbDist (Fin (n + 1) → Bool)) := by
    apply pd_ext; intro y
    simp only [ProbDist.snd, channelJointDist, ProbDist.uniform, insChannel,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    -- For each `j : Fin n`, exactly 2 pairs `(x, r)` satisfy `insOutList x j r.1 r.2 = List.ofFn y`!
    have hcount : ∀ j : Fin n,
        (∑ x : Fin n → Bool, ∑ r : Bool × Bool,
          if insOutList x j r.1 r.2 = List.ofFn y then (1 : ℝ) else 0) = 2 := by
      intro j
      -- Bijection `(x, r) ↦ (x j, (fun i : Fin (n+1) => insOutList x j r.1 r.2 [i]))`
      let e : ((Fin n → Bool) × (Bool × Bool)) ≃ Bool × (Fin (n + 1) → Bool) :=
        { toFun := fun p => (p.1 j, fun i =>
            if h1 : i.val < j.val then p.1 ⟨i.val, by omega⟩
            else if h2 : i.val = j.val then p.2.1
            else if h3 : i.val = j.val + 1 then p.2.2
            else p.1 ⟨i.val - 1, by omega⟩)
          invFun := fun q =>
            (fun i =>
              if h1 : i.val < j.val then q.2 ⟨i.val, by omega⟩
              else if h2 : i.val = j.val then q.1
              else q.2 ⟨i.val + 1, by omega⟩,
             (q.2 ⟨j.val, by omega⟩, q.2 ⟨j.val + 1, by omega⟩))
          left_inv := fun ⟨x, b1, b2⟩ => by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · ext i; dsimp only
              by_cases h1 : i.val < j.val
              · simp [h1]
              · by_cases h2 : i.val = j.val
                · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]; exact congrArg x (Fin.ext h2.symm)
                · simp only [h1, h2, ↓reduceDIte]
                  have c1 : ¬ (i.val + 1 < j.val) := by omega
                  have c2 : ¬ (i.val + 1 = j.val) := by omega
                  have c3 : ¬ (i.val + 1 = j.val + 1) := by omega
                  simp only [c1, c2, c3, ↓reduceDIte]
                  exact congrArg x (Fin.ext (Nat.add_sub_cancel i.val 1))
            · dsimp only; simp
            · dsimp only
              have c1 : ¬ (j.val + 1 < j.val) := by omega
              have c2 : ¬ (j.val + 1 = j.val) := by omega
              simp [c1, c2]
          right_inv := fun ⟨b, z⟩ => by
            refine Prod.ext ?_ ?_
            · dsimp only; simp
            · ext i; dsimp only
              by_cases h1 : i.val < j.val
              · simp [h1]
              · by_cases h2 : i.val = j.val
                · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]; exact congrArg z (Fin.ext h2.symm)
                · by_cases h3 : i.val = j.val + 1
                  · simp only [h1, h2, ↓reduceDIte]; simp only [h3, ↓reduceDIte]; exact congrArg z (Fin.ext h3.symm)
                  · simp only [h1, h2, h3, ↓reduceDIte]
                    have c1 : ¬ (i.val - 1 < j.val) := by omega
                    have c2 : ¬ (i.val - 1 = j.val) := by omega
                    simp only [c1, c2, ↓reduceDIte]
                    exact congrArg z (Fin.ext (by dsimp; omega)) }
      have heq_iff : ∀ p : (Fin n → Bool) × (Bool × Bool),
          insOutList p.1 j p.2.1 p.2.2 = List.ofFn y ↔ (e p).2 = y := by
        intro p
        rw [List.ext_getElem_iff]
        simp only [insOutList_length, List.length_ofFn, true_and, funext_iff]
        constructor
        · intro h i
          have hget := h i.val i.isLt i.isLt
          rw [insOutList_getElem p.1 j p.2.1 p.2.2 i.val i.isLt, List.getElem_ofFn] at hget
          exact hget
        · intro h i hi _
          rw [insOutList_getElem p.1 j p.2.1 p.2.2 i hi, List.getElem_ofFn]
          exact h ⟨i, hi⟩
      have hprod : (∑ x : Fin n → Bool, ∑ r : Bool × Bool,
            if insOutList x j r.1 r.2 = List.ofFn y then (1 : ℝ) else 0) =
          ∑ p : (Fin n → Bool) × (Bool × Bool),
            if insOutList p.1 j p.2.1 p.2.2 = List.ofFn y then (1 : ℝ) else 0 :=
        (Fintype.sum_prod_type (fun p : (Fin n → Bool) × (Bool × Bool) =>
          if insOutList p.1 j p.2.1 p.2.2 = List.ofFn y then (1 : ℝ) else 0)).symm
      rw [hprod]
      rw [Fintype.sum_equiv e _ (fun q : Bool × (Fin (n + 1) → Bool) => if q.2 = y then (1 : ℝ) else 0)
        (fun p => by simp only [heq_iff p])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp; norm_num
    simp_rw [hcount, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    rw [pow_succ]; field_simp; ring
  rw [hsnd]
  have hHY : shannonEntropy (ProbDist.uniform : ProbDist (Fin (n + 1) → Bool)) = (n : ℝ) + 1 := by
    rw [shannonEntropy_eq_neg_sum]
    simp only [ProbDist.uniform, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, one_div]
    rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    have hpos : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    push_cast; field_simp
  rw [hHY]
  -- 2. Conditional entropy `∑ x, (1/2)^n * H(insChannel x) = 2 + log2 n - c_n`
  have hcond : (∑ x : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x *
        shannonEntropy (insChannel n hn x)) = 2 + Real.logb 2 (n : ℝ) - c_n n := by
    have hHx : ∀ x : Fin n → Bool,
        shannonEntropy (insChannel n hn x) =
          2 + Real.logb 2 (n : ℝ) - (1 / (4 * (n : ℝ))) * ∑ j : Fin n, ∑ r : Bool × Bool,
            Real.logb 2 (M_I n x j r.1 r.2 : ℝ) := by
      intro x
      rw [shannonEntropy_eq_neg_sum]
      have hterm : ∀ y : Fin (n + 1) → Bool,
          (insChannel n hn x).pmf y * Real.logb 2 ((insChannel n hn x).pmf y) =
          (1 / (4 * (n : ℝ))) * ∑ j : Fin n, ∑ r : Bool × Bool,
            if insOutList x j r.1 r.2 = List.ofFn y then Real.logb 2 ((M_I n x j r.1 r.2 : ℝ) / (4 * (n : ℝ))) else 0 := by
        intro y
        by_cases hex : ∃ j0 : Fin n, ∃ r0 : Bool × Bool, insOutList x j0 r0.1 r0.2 = List.ofFn y
        · rcases hex with ⟨j0, r0, hj0⟩
          -- For each `k : Fin n`, there is at most ONE `r : Bool × Bool` with `insOutList x k r.1 r.2 = List.ofFn y`!
          have huniq : ∀ k : Fin n,
              (∑ r : Bool × Bool, if insOutList x k r.1 r.2 = List.ofFn y then (1 : ℝ) else 0) =
              if k ∈ insCompat x j0 r0.1 r0.2 then 1 else 0 := by
            intro k
            simp only [insCompat, Finset.mem_filter, Finset.mem_univ, true_and, hj0]
            by_cases hk : ∃ c1 c2 : Bool, insOutList x k c1 c2 = List.ofFn y
            · rcases hk with ⟨c1, c2, hc⟩
              simp only [show ∃ c1 c2 : Bool, insOutList x k c1 c2 = List.ofFn y from ⟨c1, c2, hc⟩, ↓reduceIte]
              rw [Finset.sum_eq_single (c1, c2)]
              · simp [hc]
              · intro r _ hr
                have hne : insOutList x k r.1 r.2 ≠ List.ofFn y := by
                  intro heq; apply hr
                  have heq' : insOutList x k r.1 r.2 = insOutList x k c1 c2 := heq.trans hc.symm
                  have h1 := congrArg (fun l => l[k.val]?) heq'
                  have h2 := congrArg (fun l => l[k.val + 1]?) heq'
                  rw [List.getElem?_eq_getElem (by rw [insOutList_length]; omega),
                      List.getElem?_eq_getElem (by rw [insOutList_length]; omega),
                      insOutList_getElem x k r.1 r.2 k.val (by omega),
                      insOutList_getElem x k c1 c2 k.val (by omega)] at h1
                  rw [List.getElem?_eq_getElem (by rw [insOutList_length]; omega),
                      List.getElem?_eq_getElem (by rw [insOutList_length]; omega),
                      insOutList_getElem x k r.1 r.2 (k.val + 1) (by omega),
                      insOutList_getElem x k c1 c2 (k.val + 1) (by omega)] at h2
                  simp only [lt_irrefl, ↓reduceDIte, Option.some.injEq] at h1
                  have hlt : ¬ (k.val + 1 < k.val) := by omega
                  have hne' : ¬ (k.val + 1 = k.val) := by omega
                  simp only [hlt, hne', ↓reduceDIte, Option.some.injEq] at h2
                  exact Prod.ext h1 h2
                simp only [hne, ↓reduceIte]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [hk, ↓reduceIte]
              refine Finset.sum_eq_zero (fun r _ => ?_)
              have hne : insOutList x k r.1 r.2 ≠ List.ofFn y := fun h => hk ⟨r.1, r.2, h⟩
              simp only [hne, ↓reduceIte]
          have hpmf : (insChannel n hn x).pmf y = (M_I n x j0 r0.1 r0.2 : ℝ) / (4 * (n : ℝ)) := by
            simp only [insChannel]
            simp_rw [huniq]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hfilt : Finset.univ.filter (fun k : Fin n => k ∈ insCompat x j0 r0.1 r0.2) = insCompat x j0 r0.1 r0.2 := by
              ext k; simp
            rw [hfilt]; unfold M_I; ring
          rw [hpmf]
          have hsum : (∑ j : Fin n, ∑ r : Bool × Bool,
                if insOutList x j r.1 r.2 = List.ofFn y then
                  Real.logb 2 ((M_I n x j r.1 r.2 : ℝ) / (4 * (n : ℝ)))
                else 0) =
              (M_I n x j0 r0.1 r0.2 : ℝ) * Real.logb 2 ((M_I n x j0 r0.1 r0.2 : ℝ) / (4 * (n : ℝ))) := by
            have hconst : ∀ (j : Fin n) (r : Bool × Bool),
                (if insOutList x j r.1 r.2 = List.ofFn y then
                  Real.logb 2 ((M_I n x j r.1 r.2 : ℝ) / (4 * (n : ℝ)))
                else 0) =
                (if insOutList x j r.1 r.2 = List.ofFn y then (1 : ℝ) else 0) *
                  Real.logb 2 ((M_I n x j0 r0.1 r0.2 : ℝ) / (4 * (n : ℝ))) := by
              intro j r
              split_ifs with heq
              · rw [one_mul]
                have hMI : M_I n x j r.1 r.2 = M_I n x j0 r0.1 r0.2 := by
                  simp only [M_I, insCompat]; congr 1; ext k; simp [heq, hj0]
                rw [hMI]
              · simp
            simp_rw [hconst, ← Finset.sum_mul, huniq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hfilt : Finset.univ.filter (fun k : Fin n => k ∈ insCompat x j0 r0.1 r0.2) = insCompat x j0 r0.1 r0.2 := by
              ext k; simp
            rw [hfilt]; rfl
          rw [hsum]; ring
        · push Not at hex
          have hpmf : (insChannel n hn x).pmf y = 0 := by
            simp only [insChannel]
            rw [Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun r _ => by simp only [hex j r, ↓reduceIte])), mul_zero]
          rw [hpmf, zero_mul,
            Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun r _ => by simp only [hex j r, ↓reduceIte])), mul_zero]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin n,
          (∑ y : Fin (n + 1) → Bool, ∑ r : Bool × Bool,
            if insOutList x j r.1 r.2 = List.ofFn y then
              Real.logb 2 ((M_I n x j r.1 r.2 : ℝ) / (4 * (n : ℝ)))
            else 0) =
          ∑ r : Bool × Bool, (Real.logb 2 (M_I n x j r.1 r.2 : ℝ) - (2 + Real.logb 2 (n : ℝ))) := by
        intro j
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        let y0 : Fin (n + 1) → Bool := fun i =>
          (insOutList x j r.1 r.2)[i.val]'(by rw [insOutList_length]; exact i.isLt)
        rw [Finset.sum_eq_single y0]
        · have hy0 : insOutList x j r.1 r.2 = List.ofFn y0 := by
            rw [List.ext_getElem_iff]
            refine ⟨by rw [insOutList_length, List.length_ofFn], fun i hi _ => ?_⟩
            rw [insOutList_length] at hi
            rw [List.getElem_ofFn]
          simp only [hy0, ↓reduceIte]
          have hMI_pos : (0 : ℝ) < (M_I n x j r.1 r.2 : ℝ) := by
            have : 0 < M_I n x j r.1 r.2 := Finset.card_pos.mpr ⟨j, (insCompat_interval x j r.1 r.2).1⟩
            exact_mod_cast this
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          rw [Real.logb_div (ne_of_gt hMI_pos) (by positivity),
              Real.logb_mul (by norm_num) (ne_of_gt hn_pos)]
          have hlog4 : Real.logb 2 4 = 2 := by
            have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
          rw [hlog4]
        · intro y _ hy
          have hne : insOutList x j r.1 r.2 ≠ List.ofFn y := by
            intro heq; apply hy; ext i
            have := congrArg (fun l => l[i.val]?) heq
            rw [List.getElem?_eq_getElem (by rw [insOutList_length]; exact i.isLt),
                List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), Option.some.injEq,
                List.getElem_ofFn] at this
            exact this.symm
          simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
      push_cast; field_simp; ring
    simp_rw [hHx, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x * (2 + Real.logb 2 (n : ℝ))) =
        2 + Real.logb 2 (n : ℝ) := by
      rw [← Finset.sum_mul, (ProbDist.uniform : ProbDist (Fin n → Bool)).sum_one, one_mul]
    rw [h1]
    congr 1
    rw [c_n_eq_ins n hn]
    simp only [ProbDist.uniform, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun r _ => ?_))
    dsimp only
    have h2n : (1 / 2 : ℝ) ^ (n + 2) = ((2 : ℝ) ^ n)⁻¹ * (1 / 4 : ℝ) := by
      rw [pow_add, one_div, inv_pow]; norm_num
    rw [h2n]; ring
  rw [hcond]; ring

/-! ## Lipschitz continuity of entropy & single-edit MI on the neighborhood `N_nbhd n` -/

/-- Neighborhood `N = {P | ∀ x, 2^{-(n+1)} ≤ P.pmf x}` of `U_n`. -/
def N_nbhd (n : ℕ) (P : ProbDist (Fin n → Bool)) : Prop :=
  ∀ x : Fin n → Bool, (1 / 2 : ℝ) ^ (n + 1) ≤ P.pmf x

lemma uniform_mem_N_nbhd (n : ℕ) : N_nbhd n (ProbDist.uniform : ProbDist (Fin n → Bool)) := by
  intro x
  simp only [ProbDist.uniform, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div]
  rw [pow_succ, inv_pow]
  have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  linarith

/-- Elementary Lipschitz bound for `x ↦ -x log2 x` on `[c, 1]` (`0 < c ≤ 1`). -/
lemma neg_mul_logb_lipschitz {c : ℝ} (hc : 0 < c) {x y : ℝ} (hx : c ≤ x) (hx1 : x ≤ 1)
    (hy : c ≤ y) (hy1 : y ≤ 1) :
    |(-x * Real.logb 2 x) - (-y * Real.logb 2 y)| ≤
      (|Real.logb 2 c| + 1 / Real.log 2) * |x - y| := by
  -- Apply Mean Value Theorem to `f(t) = -t * log t / log 2` on `[min x y, max x y] ⊆ [c, 1]`
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ t ∈ Set.Icc c 1,
      HasDerivAt (fun u => -u * Real.logb 2 u) (-(Real.logb 2 t + 1 / Real.log 2)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hc ht.1
    have h1 : HasDerivAt (fun u => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log (ne_of_gt ht_pos))
    have h2 : HasDerivAt (fun u => -(u * Real.log u) / Real.log 2)
        (-(1 * Real.log t + t * t⁻¹) / Real.log 2) t := (h1.neg).div_const (Real.log 2)
    have heq : (fun u => -(u * Real.log u) / Real.log 2) = (fun u => -u * Real.logb 2 u) := by
      ext u; simp [Real.logb]; ring
    rw [heq] at h2
    convert h2 using 1
    rw [mul_inv_cancel₀ (ne_of_gt ht_pos), one_mul, Real.logb]
    ring
  have hbound : ∀ t ∈ Set.Icc c 1,
      ‖-(Real.logb 2 t + 1 / Real.log 2)‖ ≤ |Real.logb 2 c| + 1 / Real.log 2 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_neg]
    have ht_pos : 0 < t := lt_of_lt_of_le hc ht.1
    have hlog_le : |Real.logb 2 t| ≤ |Real.logb 2 c| := by
      have h1 : Real.logb 2 c ≤ Real.logb 2 t := Real.logb_le_logb_of_le (by norm_num) hc ht.1
      have h2 : Real.logb 2 t ≤ 0 := by
        rw [Real.logb]; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (le_of_lt ht_pos) ht.2) (le_of_lt hln2_pos)
      rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
    calc |Real.logb 2 t + 1 / Real.log 2|
        ≤ |Real.logb 2 t| + |1 / Real.log 2| := abs_add_le _ _
      _ = |Real.logb 2 t| + 1 / Real.log 2 := by rw [abs_of_pos (div_pos one_pos hln2_pos)]
      _ ≤ |Real.logb 2 c| + 1 / Real.log 2 := by linarith
  have hconv : Convex ℝ (Set.Icc c 1) := convex_Icc c 1
  have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound ⟨hx, hx1⟩ ⟨hy, hy1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm y x, abs_sub_comm (-y * Real.logb 2 y)] at hlip
  exact hlip

/-- On `{P | ∀ a, c ≤ P.pmf a}`, `shannonEntropy` is Lipschitz in `ℓ_1` norm. -/
lemma shannonEntropy_lipschitz_lower {α : Type*} [Fintype α] {c : ℝ} (hc : 0 < c)
    (P Q : ProbDist α) (hP : ∀ a, c ≤ P.pmf a) (hQ : ∀ a, c ≤ Q.pmf a) :
    |shannonEntropy P - shannonEntropy Q| ≤
      (|Real.logb 2 c| + 1 / Real.log 2) * ∑ a : α, |P.pmf a - Q.pmf a| := by
  have hP1 : ∀ a, P.pmf a ≤ 1 := fun a => by
    have := Finset.single_le_sum (fun b _ => P.nonneg b) (Finset.mem_univ a); linarith [P.sum_one]
  have hQ1 : ∀ a, Q.pmf a ≤ 1 := fun a => by
    have := Finset.single_le_sum (fun b _ => Q.nonneg b) (Finset.mem_univ a); linarith [Q.sum_one]
  rw [shannonEntropy_eq_neg_sum, shannonEntropy_eq_neg_sum]
  have hsub : (-∑ a : α, P.pmf a * Real.logb 2 (P.pmf a)) - (-∑ a : α, Q.pmf a * Real.logb 2 (Q.pmf a)) =
      ∑ a : α, ((-P.pmf a * Real.logb 2 (P.pmf a)) - (-Q.pmf a * Real.logb 2 (Q.pmf a))) := by
    rw [Finset.sum_sub_distrib]; simp [neg_mul, Finset.sum_neg_distrib]
  rw [hsub, Finset.mul_sum]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum (fun a _ => neg_mul_logb_lipschitz hc (hP a) (hP1 a) (hQ a) (hQ1 a)))

/-- Every output word of `delChannel n` has output probability at least `2^{-(n+1)} / n` on `N_nbhd n`. -/
lemma delChannel_snd_lower (n : ℕ) (hn : 0 < n) (P : ProbDist (Fin n → Bool)) (hP : N_nbhd n P)
    (y : Fin (n - 1) → Bool) :
    (1 / 2 : ℝ) ^ (n + 1) / (n : ℝ) ≤ (channelJointDist P (delChannel n hn)).snd.pmf y := by
  -- Construct `x0 : Fin n → Bool` by prepending `false` to `y`; deleting index `0` yields `y`!
  let x0 : Fin n → Bool := fun i =>
    if h : i.val = 0 then false else y ⟨i.val - 1, by omega⟩
  have hdel : delOutList x0 ⟨0, hn⟩ = List.ofFn y := by
    rw [List.ext_getElem_iff]
    refine ⟨by rw [delOutList_length, List.length_ofFn], fun i hi _ => ?_⟩
    rw [delOutList_length] at hi
    rw [delOutList_getElem x0 ⟨0, hn⟩ i hi, List.getElem_ofFn]
    simp [x0]
  have hle : P.pmf x0 * (delChannel n hn x0).pmf y ≤
      (channelJointDist P (delChannel n hn)).snd.pmf y :=
    Finset.single_le_sum (fun x _ => mul_nonneg (P.nonneg x) ((delChannel n hn x).nonneg y)) (Finset.mem_univ x0)
  have hW : 1 / (n : ℝ) ≤ (delChannel n hn x0).pmf y := by
    simp only [delChannel]
    have hsum : (1 : ℝ) ≤ ∑ j : Fin n, if delOutList x0 j = List.ofFn y then 1 else 0 := by
      have := Finset.single_le_sum (f := fun j : Fin n => if delOutList x0 j = List.ofFn y then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ ⟨0, hn⟩)
      simpa [hdel] using this
    nlinarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  have hP0 := hP x0
  calc (1 / 2 : ℝ) ^ (n + 1) / (n : ℝ)
      = (1 / 2 : ℝ) ^ (n + 1) * (1 / (n : ℝ)) := by ring
    _ ≤ P.pmf x0 * (delChannel n hn x0).pmf y := mul_le_mul hP0 hW (by positivity) (P.nonneg x0)
    _ ≤ (channelJointDist P (delChannel n hn)).snd.pmf y := hle

/-- Every output word of `insChannel n` has output probability at least `2^{-(n+1)} / (4n)` on `N_nbhd n`. -/
lemma insChannel_snd_lower (n : ℕ) (hn : 0 < n) (P : ProbDist (Fin n → Bool)) (hP : N_nbhd n P)
    (y : Fin (n + 1) → Bool) :
    (1 / 2 : ℝ) ^ (n + 1) / (4 * (n : ℝ)) ≤ (channelJointDist P (insChannel n hn)).snd.pmf y := by
  -- Construct `x0 : Fin n → Bool` with `x0 0 = false`, `x0 i = y (i + 1)` for `i ≥ 1`;
  -- replacing index `0` by `(y 0, y 1)` yields `y`!
  let x0 : Fin n → Bool := fun i =>
    if h : i.val = 0 then false else y ⟨i.val + 1, by omega⟩
  have hins : insOutList x0 ⟨0, hn⟩ (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) = List.ofFn y := by
    rw [List.ext_getElem_iff]
    refine ⟨by rw [insOutList_length, List.length_ofFn], fun i hi _ => ?_⟩
    rw [insOutList_length] at hi
    rw [insOutList_getElem x0 ⟨0, hn⟩ (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) i hi, List.getElem_ofFn]
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases h1 : i = 1
      · subst h1; simp
      · have c1 : ¬ (i < 0) := by omega
        have c2 : ¬ (i - 1 = 0) := by omega
        simp only [c1, h0, h1, ↓reduceDIte, x0, c2]
        exact congrArg y (Fin.ext (by dsimp; omega))
  have hle : P.pmf x0 * (insChannel n hn x0).pmf y ≤
      (channelJointDist P (insChannel n hn)).snd.pmf y :=
    Finset.single_le_sum (fun x _ => mul_nonneg (P.nonneg x) ((insChannel n hn x).nonneg y)) (Finset.mem_univ x0)
  have hW : 1 / (4 * (n : ℝ)) ≤ (insChannel n hn x0).pmf y := by
    simp only [insChannel]
    have hsum1 : (1 : ℝ) ≤ ∑ r : Bool × Bool, if insOutList x0 ⟨0, hn⟩ r.1 r.2 = List.ofFn y then 1 else 0 := by
      have hle1 := Finset.single_le_sum
        (f := fun r : Bool × Bool => if insOutList x0 ⟨0, hn⟩ r.1 r.2 = List.ofFn y then (1 : ℝ) else 0)
        (fun r _ => by split_ifs <;> norm_num) (Finset.mem_univ (y ⟨0, by omega⟩, y ⟨1, by omega⟩))
      rw [if_pos hins] at hle1
      exact hle1
    have hsum2 : (1 : ℝ) ≤ ∑ j : Fin n, ∑ r : Bool × Bool,
        if insOutList x0 j r.1 r.2 = List.ofFn y then 1 else 0 := by
      have := Finset.single_le_sum
        (f := fun j : Fin n => ∑ r : Bool × Bool, if insOutList x0 j r.1 r.2 = List.ofFn y then (1 : ℝ) else 0)
        (fun j _ => Finset.sum_nonneg (fun r _ => by split_ifs <;> norm_num)) (Finset.mem_univ ⟨0, hn⟩)
      linarith
    nlinarith [show (0 : ℝ) ≤ 1 / (4 * (n : ℝ)) by positivity]
  have hP0 := hP x0
  calc (1 / 2 : ℝ) ^ (n + 1) / (4 * (n : ℝ))
      = (1 / 2 : ℝ) ^ (n + 1) * (1 / (4 * (n : ℝ))) := by ring
    _ ≤ P.pmf x0 * (insChannel n hn x0).pmf y := mul_le_mul hP0 hW (by positivity) (P.nonneg x0)
    _ ≤ (channelJointDist P (insChannel n hn)).snd.pmf y := hle

/-- `ℓ_1` contraction for channel output marginals. -/
lemma channel_snd_l1_le {α β : Type*} [Fintype α] [Fintype β]
    (P Q : ProbDist α) (W : α → ProbDist β) :
    ∑ b : β, |(channelJointDist P W).snd.pmf b - (channelJointDist Q W).snd.pmf b| ≤
      ∑ a : α, |P.pmf a - Q.pmf a| := by
  calc ∑ b : β, |(channelJointDist P W).snd.pmf b - (channelJointDist Q W).snd.pmf b|
      = ∑ b : β, |∑ a : α, (P.pmf a - Q.pmf a) * (W a).pmf b| := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        simp only [ProbDist.snd, channelJointDist, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl (fun a _ => by ring)
    _ ≤ ∑ b : β, ∑ a : α, |P.pmf a - Q.pmf a| * (W a).pmf b := by
        refine Finset.sum_le_sum (fun b _ => le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
        refine Finset.sum_le_sum (fun a _ => by rw [abs_mul, abs_of_nonneg ((W a).nonneg b)])
    _ = ∑ a : α, |P.pmf a - Q.pmf a| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => by rw [← Finset.mul_sum, (W a).sum_one, mul_one])

/-- Lipschitz bound for `D_n` and `R_n` on `N_nbhd n`. -/
lemma D_n_lipschitz_N_nbhd (n : ℕ) (hn : 0 < n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ P Q : ProbDist (Fin n → Bool), N_nbhd n P → N_nbhd n Q →
      |D_n n hn P - D_n n hn Q| ≤ L * ∑ x : Fin n → Bool, |P.pmf x - Q.pmf x| := by
  set c : ℝ := (1 / 2 : ℝ) ^ (n + 1) / (n : ℝ)
  have hc : 0 < c := by positivity
  refine ⟨(|Real.logb 2 c| + 1 / Real.log 2) + (n : ℝ), by positivity, fun P Q hP hQ => ?_⟩
  unfold D_n
  rw [mutualInfo_channelJoint, mutualInfo_channelJoint]
  have h1 := shannonEntropy_lipschitz_lower hc _ _ (delChannel_snd_lower n hn P hP) (delChannel_snd_lower n hn Q hQ)
  have h2 := channel_snd_l1_le P Q (delChannel n hn)
  have h3 : |∑ x : Fin n → Bool, P.pmf x * shannonEntropy (delChannel n hn x) -
             ∑ x : Fin n → Bool, Q.pmf x * shannonEntropy (delChannel n hn x)| ≤
      (n : ℝ) * ∑ x : Fin n → Bool, |P.pmf x - Q.pmf x| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun x _ => ?_))
    have hsub : P.pmf x * shannonEntropy (delChannel n hn x) - Q.pmf x * shannonEntropy (delChannel n hn x) =
        (P.pmf x - Q.pmf x) * shannonEntropy (delChannel n hn x) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (entropy_nonneg _)]
    have hHle : shannonEntropy (delChannel n hn x) ≤ (n : ℝ) := by
      have hcard := shannonEntropy_le_log2_card (delChannel n hn x)
      rw [log2_eq_logb] at hcard
      simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hcard
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hcard
      have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      linarith
    nlinarith [abs_nonneg (P.pmf x - Q.pmf x)]
  have hC_nn : 0 ≤ |Real.logb 2 c| + 1 / Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  calc |(shannonEntropy (channelJointDist P (delChannel n hn)).snd -
          ∑ x, P.pmf x * shannonEntropy (delChannel n hn x)) -
        (shannonEntropy (channelJointDist Q (delChannel n hn)).snd -
          ∑ x, Q.pmf x * shannonEntropy (delChannel n hn x))|
      = |(shannonEntropy (channelJointDist P (delChannel n hn)).snd -
          shannonEntropy (channelJointDist Q (delChannel n hn)).snd) -
         (∑ x, P.pmf x * shannonEntropy (delChannel n hn x) -
          ∑ x, Q.pmf x * shannonEntropy (delChannel n hn x))| := by ring_nf
    _ ≤ |shannonEntropy (channelJointDist P (delChannel n hn)).snd -
         shannonEntropy (channelJointDist Q (delChannel n hn)).snd| +
        |∑ x, P.pmf x * shannonEntropy (delChannel n hn x) -
         ∑ x, Q.pmf x * shannonEntropy (delChannel n hn x)| := abs_sub _ _
    _ ≤ (|Real.logb 2 c| + 1 / Real.log 2) * (∑ x, |P.pmf x - Q.pmf x|) +
        (n : ℝ) * (∑ x, |P.pmf x - Q.pmf x|) := by
        nlinarith
    _ = ((|Real.logb 2 c| + 1 / Real.log 2) + (n : ℝ)) * ∑ x, |P.pmf x - Q.pmf x| := by ring

lemma R_n_lipschitz_N_nbhd (n : ℕ) (hn : 0 < n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ P Q : ProbDist (Fin n → Bool), N_nbhd n P → N_nbhd n Q →
      |R_n n hn P - R_n n hn Q| ≤ L * ∑ x : Fin n → Bool, |P.pmf x - Q.pmf x| := by
  set c : ℝ := (1 / 2 : ℝ) ^ (n + 1) / (4 * (n : ℝ))
  have hc : 0 < c := by positivity
  refine ⟨(|Real.logb 2 c| + 1 / Real.log 2) + ((n : ℝ) + 1), by positivity, fun P Q hP hQ => ?_⟩
  unfold R_n
  rw [mutualInfo_channelJoint, mutualInfo_channelJoint]
  have h1 := shannonEntropy_lipschitz_lower hc _ _ (insChannel_snd_lower n hn P hP) (insChannel_snd_lower n hn Q hQ)
  have h2 := channel_snd_l1_le P Q (insChannel n hn)
  have h3 : |∑ x : Fin n → Bool, P.pmf x * shannonEntropy (insChannel n hn x) -
             ∑ x : Fin n → Bool, Q.pmf x * shannonEntropy (insChannel n hn x)| ≤
      ((n : ℝ) + 1) * ∑ x : Fin n → Bool, |P.pmf x - Q.pmf x| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun x _ => ?_))
    have hsub : P.pmf x * shannonEntropy (insChannel n hn x) - Q.pmf x * shannonEntropy (insChannel n hn x) =
        (P.pmf x - Q.pmf x) * shannonEntropy (insChannel n hn x) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (entropy_nonneg _)]
    have hHle : shannonEntropy (insChannel n hn x) ≤ (n : ℝ) + 1 := by
      have hcard := shannonEntropy_le_log2_card (insChannel n hn x)
      rw [log2_eq_logb] at hcard
      simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hcard
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hcard
      push_cast at hcard; exact hcard
    nlinarith [abs_nonneg (P.pmf x - Q.pmf x)]
  have hC_nn : 0 ≤ |Real.logb 2 c| + 1 / Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  calc |(shannonEntropy (channelJointDist P (insChannel n hn)).snd -
          ∑ x, P.pmf x * shannonEntropy (insChannel n hn x)) -
        (shannonEntropy (channelJointDist Q (insChannel n hn)).snd -
          ∑ x, Q.pmf x * shannonEntropy (insChannel n hn x))|
      = |(shannonEntropy (channelJointDist P (insChannel n hn)).snd -
          shannonEntropy (channelJointDist Q (insChannel n hn)).snd) -
         (∑ x, P.pmf x * shannonEntropy (insChannel n hn x) -
          ∑ x, Q.pmf x * shannonEntropy (insChannel n hn x))| := by ring_nf
    _ ≤ |shannonEntropy (channelJointDist P (insChannel n hn)).snd -
         shannonEntropy (channelJointDist Q (insChannel n hn)).snd| +
        |∑ x, P.pmf x * shannonEntropy (insChannel n hn x) -
         ∑ x, Q.pmf x * shannonEntropy (insChannel n hn x)| := abs_sub _ _
    _ ≤ (|Real.logb 2 c| + 1 / Real.log 2) * (∑ x, |P.pmf x - Q.pmf x|) +
        ((n : ℝ) + 1) * (∑ x, |P.pmf x - Q.pmf x|) := by
        nlinarith
    _ = ((|Real.logb 2 c| + 1 / Real.log 2) + ((n : ℝ) + 1)) * ∑ x, |P.pmf x - Q.pmf x| := by ring

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
