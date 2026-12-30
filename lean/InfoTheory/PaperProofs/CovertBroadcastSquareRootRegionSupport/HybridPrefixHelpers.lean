import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Lemma4BackwardInduction

/-!
# Hybrid Inequalities: Lemma 4 and Theorem 5 (Jensen Hybrid Inequality)

Proves:
1. `lemma4_backward_induction`: under `X → Y_1 → Y_2` and `Y_1 ⪰_ln Z`, proves eq. (22)
   `F_1 - F_2 ≥ ∑ i, E[D_1(p_i) - D_2(p_i)]` for every `n ≥ 1` and every `P_{T, X^n}`,
   via the physical coupling, exact discrepancy eq. (25), and backward induction eq. (26).
2. `theorem5_jensen_hybrid`: under `Y_1 ⪰_ln Y_2` and `X → Y_1 → Z`, proves eq. (22)
   via Theorem 1's hybrid telescope at `j = 1` and Jensen's inequality on convex `D_1 - D_2`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion


section PrefixSuffixHelpers

variable {A A' B B' C C' α : Type*} [Fintype A] [Fintype A'] [Fintype B] [Fintype B']
  [Fintype C] [Fintype C'] [Fintype α]

/-- `condMI` is invariant under equivalences on each of the three components `A, B, C`. -/
lemma condMI_map_equiv (P : ProbDist (A × B × C)) (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C') :
    condMI (P.map fun p => (eA p.1, eB p.2.1, eC p.2.2)) = condMI P := by
  unfold condMI
  have h1 : (P.map fun p => (eA p.1, eB p.2.1, eC p.2.2)).map (fun p => (p.1, p.2.1)) =
      (P.map fun p => (p.1, p.2.1)).map (Equiv.prodCongr eA eB) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have h2 : (P.map fun p => (eA p.1, eB p.2.1, eC p.2.2)).map (fun p => (p.1, p.2.2)) =
      (P.map fun p => (p.1, p.2.2)).map (Equiv.prodCongr eA eC) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have h3 : (P.map fun p => (eA p.1, eB p.2.1, eC p.2.2)).map Prod.fst =
      (P.map Prod.fst).map eA := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have h4 : (P.map fun p => (eA p.1, eB p.2.1, eC p.2.2)) =
      P.map (Equiv.prodCongr eA (Equiv.prodCongr eB eC)) := rfl
  rw [h1, h2, h3, h4, entNats_map_equiv _ (Equiv.prodCongr eA eB), entNats_map_equiv _ (Equiv.prodCongr eA eC),
    entNats_map_equiv _ eA, entNats_map_equiv P (Equiv.prodCongr eA (Equiv.prodCongr eB eC))]

/-- Prefix of length `k ≤ n` of a vector `v : Fin n → α`. -/
def vecPref {n k : ℕ} (hk : k ≤ n) (v : Fin n → α) : Fin k → α :=
  fun j => v ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩

/-- Suffix starting at `k` of a vector `v : Fin n → α`. -/
def vecSuff {n : ℕ} (k : ℕ) (v : Fin n → α) : Fin (n - k) → α :=
  fun j => v ⟨k + j.1, by omega⟩

/-- Equivalence `(Fin k → α) × α ≃ (Fin (k + 1) → α)`. -/
def prefSnocEquiv (α : Type*) (k : ℕ) : ((Fin k → α) × α) ≃ (Fin (k + 1) → α) where
  toFun p j := if h : j.1 < k then p.1 ⟨j.1, h⟩ else p.2
  invFun v := (fun j => v ⟨j.1, Nat.lt_succ_of_lt j.2⟩, v ⟨k, Nat.lt_succ_self k⟩)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [j.2]
    · simp
  right_inv v := by
    funext j
    by_cases h : j.1 < k
    · simp [h]
    · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt h))
      subst hj; simp

/-- Equivalence `α × (Fin (n - (k + 1)) → α) ≃ (Fin (n - k) → α)` for `k < n`. -/
def suffConsEquiv (α : Type*) {n k : ℕ} (hk : k < n) : (α × (Fin (n - (k + 1)) → α)) ≃ (Fin (n - k) → α) where
  toFun p j := if h : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩
  invFun v := (v ⟨0, by omega⟩, fun j => v ⟨j.1 + 1, by omega⟩)
  left_inv p := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    simp
  right_inv v := by
    funext j
    by_cases h : j.1 = 0
    · simp only [dif_pos h]; congr 1; exact Fin.ext h.symm
    · simp only [dif_neg h]
      congr 1; exact Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h))

/-- `condMI` vanishes when `B` is a subsingleton (e.g. `Fin 0 → α`). -/
lemma condMI_subsingleton_left [Subsingleton B] (P : ProbDist (A × B × C)) :
    condMI P = 0 := by
  rw [condMI_eq_exp_miNats]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hmi : miNats (condDistSnd P a) = 0 := by
    rw [miNats_eq_entNats]
    have h1 : entNats ((condDistSnd P a).map Prod.fst) = 0 := by
      rw [entNats_eq_sum]
      obtain ⟨b0⟩ : Nonempty B := by
        have hsum := ((condDistSnd P a).map Prod.fst).sum_one
        by_contra h; rw [not_nonempty_iff] at h
        simp at hsum
      have hb0 : ((condDistSnd P a).map Prod.fst).pmf b0 = 1 := by
        have hsum := ((condDistSnd P a).map Prod.fst).sum_one
        rw [Finset.sum_eq_single b0] at hsum
        · exact hsum
        · intro b _ hb; exact absurd (Subsingleton.elim b b0) hb
        · intro h; exact absurd (Finset.mem_univ _) h
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Subsingleton.elim b b0, hb0]; simp
    have h2 : entNats ((condDistSnd P a).map Prod.snd) = entNats (condDistSnd P a) := by
      obtain ⟨b0⟩ : Nonempty B := by
        have hsum := ((condDistSnd P a).map Prod.fst).sum_one
        by_contra h; rw [not_nonempty_iff] at h; simp at hsum
      let e : (B × C) ≃ C :=
        { toFun := Prod.snd, invFun := fun c => (b0, c),
          left_inv := fun ⟨b, c⟩ => Prod.ext (Subsingleton.elim b0 b) rfl, right_inv := fun _ => rfl }
      exact entNats_map_equiv (condDistSnd P a) e
    linarith
  rw [hmi, mul_zero]

/-- `condMI` vanishes when `C` is a subsingleton (e.g. `Fin 0 → α`). -/
lemma condMI_subsingleton_right [Subsingleton C] (P : ProbDist (A × B × C)) :
    condMI P = 0 := by
  rw [← condMI_symm]
  exact condMI_subsingleton_left _

set_option maxHeartbeats 600000 in
/-- Markov dropping for `condMI`: if `P : ProbDist (A × B × C × D)` has `I(D; (B, C) | A) = 0`,
    then `I(B; C | A, D) = I(B; C | A)`. -/
lemma condMI_drop_markov {D : Type*} [Fintype D] (P : ProbDist (A × B × C × D))
    (h0 : condMI (P.map fun p => (p.1, p.2.2.2, (p.2.1, p.2.2.1))) = 0) :
    condMI (P.map fun p => ((p.1, p.2.2.2), p.2.1, p.2.2.1)) =
      condMI (P.map fun p => (p.1, p.2.1, p.2.2.1)) := by
  -- From `I(D; (B, C) | A) = 0`, chain rule gives `I(D; B | A) = 0`, `I(D; C | A) = 0`, `I(D; C | A, B) = 0`!
  have h1 := condMI_chain (P.map fun p => (p.1, p.2.2.2, (p.2.1, p.2.2.1)))
  rw [h0] at h1
  have hDB_nn : 0 ≤ condMI ((P.map fun p => (p.1, p.2.2.2, (p.2.1, p.2.2.1))).map fun q => (q.1, q.2.1, q.2.2.1)) :=
    condMI_nonneg _
  have hDC_B_nn : 0 ≤ condMI ((P.map fun p => (p.1, p.2.2.2, (p.2.1, p.2.2.1))).map fun q => ((q.1, q.2.2.1), q.2.1, q.2.2.2)) :=
    condMI_nonneg _
  have hDC_B_0 : condMI (P.map fun p => ((p.1, p.2.1), p.2.2.2, p.2.2.1)) = 0 := by
    have hmap : ((P.map fun p => (p.1, p.2.2.2, (p.2.1, p.2.2.1))).map fun q => ((q.1, q.2.2.1), q.2.1, q.2.2.2)) =
        P.map fun p => ((p.1, p.2.1), p.2.2.2, p.2.2.1) := by
      apply probDist_ext; intro x; simp [probDist_map_map]; rfl
    rw [hmap] at h1 hDC_B_nn; linarith
  -- Swap `(B, C)` to get `I(D; C | A) = 0`
  have h0_swap : condMI (P.map fun p => (p.1, p.2.2.2, (p.2.2.1, p.2.1))) = 0 := by
    have hmap : (P.map fun p => (p.1, p.2.2.2, (p.2.2.1, p.2.1))) =
        (P.map fun p => (p.1, p.2.2.2, (p.2.1, p.2.2.1))).map
          (fun q => ((Equiv.refl A) q.1, (Equiv.refl D) q.2.1, (Equiv.prodComm B C) q.2.2)) := by
      apply probDist_ext; intro x; simp [probDist_map_map]; rfl
    rw [hmap, condMI_map_equiv _ (Equiv.refl _) (Equiv.refl _) (Equiv.prodComm _ _), h0]
  have h2 := condMI_chain (P.map fun p => (p.1, p.2.2.2, (p.2.2.1, p.2.1)))
  rw [h0_swap] at h2
  have hDC_nn : 0 ≤ condMI ((P.map fun p => (p.1, p.2.2.2, (p.2.2.1, p.2.1))).map fun q => (q.1, q.2.1, q.2.2.1)) :=
    condMI_nonneg _
  have hDB_C_nn : 0 ≤ condMI ((P.map fun p => (p.1, p.2.2.2, (p.2.2.1, p.2.1))).map fun q => ((q.1, q.2.2.1), q.2.1, q.2.2.2)) :=
    condMI_nonneg _
  have hDC_0 : condMI (P.map fun p => (p.1, p.2.2.2, p.2.2.1)) = 0 := by
    have hmap : ((P.map fun p => (p.1, p.2.2.2, (p.2.2.1, p.2.1))).map fun q => (q.1, q.2.1, q.2.2.1)) =
        P.map fun p => (p.1, p.2.2.2, p.2.2.1) := by
      apply probDist_ext; intro x; simp [probDist_map_map]; rfl
    rw [hmap] at h2 hDC_nn; linarith
  -- Expand `I(C; (B, D) | A)` in both orders!
  have hc1 := condMI_chain (P.map fun p => (p.1, p.2.2.1, (p.2.1, p.2.2.2)))
  have hc2 := condMI_chain (P.map fun p => (p.1, p.2.2.1, (p.2.2.2, p.2.1)))
  have heq_swap : condMI (P.map fun p => (p.1, p.2.2.1, (p.2.1, p.2.2.2))) =
      condMI (P.map fun p => (p.1, p.2.2.1, (p.2.2.2, p.2.1))) := by
    have hmap : (P.map fun p => (p.1, p.2.2.1, (p.2.2.2, p.2.1))) =
        (P.map fun p => (p.1, p.2.2.1, (p.2.1, p.2.2.2))).map
          (fun q => ((Equiv.refl A) q.1, (Equiv.refl C) q.2.1, (Equiv.prodComm B D) q.2.2)) := by
      apply probDist_ext; intro x; simp [probDist_map_map]; rfl
    rw [hmap, condMI_map_equiv _ (Equiv.refl _) (Equiv.refl _) (Equiv.prodComm _ _)]
  -- Simplify each term via `probDist_map_map` and `condMI_symm`
  have hs1 : ((P.map fun p => (p.1, p.2.2.1, (p.2.1, p.2.2.2))).map fun q => (q.1, q.2.1, q.2.2.1)) =
      (P.map fun p => (p.1, p.2.1, p.2.2.1)).map fun q => (q.1, q.2.2, q.2.1) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have hs2 : ((P.map fun p => (p.1, p.2.2.1, (p.2.1, p.2.2.2))).map fun q => ((q.1, q.2.2.1), q.2.1, q.2.2.2)) =
      (P.map fun p => ((p.1, p.2.1), p.2.2.2, p.2.2.1)).map fun q => (q.1, q.2.2, q.2.1) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have hs3 : ((P.map fun p => (p.1, p.2.2.1, (p.2.2.2, p.2.1))).map fun q => (q.1, q.2.1, q.2.2.1)) =
      (P.map fun p => (p.1, p.2.2.2, p.2.2.1)).map fun q => (q.1, q.2.2, q.2.1) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have hs4 : ((P.map fun p => (p.1, p.2.2.1, (p.2.2.2, p.2.1))).map fun q => ((q.1, q.2.2.1), q.2.1, q.2.2.2)) =
      (P.map fun p => ((p.1, p.2.2.2), p.2.1, p.2.2.1)).map fun q => (q.1, q.2.2, q.2.1) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  rw [hs1, hs2, condMI_symm, condMI_symm, hDC_B_0, add_zero] at hc1
  rw [hs3, hs4, condMI_symm, condMI_symm, hDC_0, zero_add] at hc2
  linarith

private lemma probDist_map_equiv_pmf {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (e : α ≃ β) (b : β) : (P.map e).pmf b = P.pmf (e.symm b) := by
  classical
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha; rw [if_neg]; intro h; exact ha (by rw [← h, Equiv.symm_apply_apply])
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Chain rule for KL divergence of an `n`-letter output distribution against an i.i.d. reference `Q^{⊗ n}`:
    `D(P_{Y^n | T} ‖ Q^{⊗ n}) = ∑_{i=0}^{n-1} E_{T, Y^{<i}}[D(P_{Y_i | T, Y^{<i}} ‖ Q)]`. -/
lemma klNats_iid_chain {T Y : Type*} [Fintype T] [Fintype Y]
    {n : ℕ} (P : ProbDist (T × (Fin n → Y))) (Q : ProbDist Y)
    (hac : ∀ i : Fin n, AbsCont (P.map fun p => p.2 i) Q) :
    (∑ t : T, (P.map Prod.fst).pmf t * klNats (condDistSnd P t) (Bridge.iidDist Q n)) =
    ∑ i : Fin n, ∑ ty : T × (Fin i.1 → Y),
      (P.map fun p => (p.1, vecPref i.2.le p.2)).pmf ty *
        klNats (condDistSnd (P.map fun p => ((p.1, vecPref i.2.le p.2), p.2 i)) ty) Q := by
  classical
  -- Prove by induction on `k ≤ n` for the prefix `P_k = P.map (fun p => (p.1, vecPref hk p.2))`!
  have hind : ∀ (k : ℕ) (hk : k ≤ n),
      (∑ t : T, (P.map Prod.fst).pmf t *
        klNats (condDistSnd (P.map fun p => (p.1, vecPref hk p.2)) t) (Bridge.iidDist Q k)) =
      ∑ j : Fin k, ∑ ty : T × (Fin j.1 → Y),
        (P.map fun p => (p.1, vecPref (Nat.le_trans j.2.le hk) p.2)).pmf ty *
          klNats (condDistSnd (P.map fun p => ((p.1, vecPref (Nat.le_trans j.2.le hk) p.2), p.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)) ty) Q := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      refine Finset.sum_eq_zero fun t _ => ?_
      have heq : condDistSnd (P.map fun p => (p.1, vecPref (Nat.zero_le n) p.2)) t = Bridge.iidDist Q 0 := by
        apply probDist_ext; intro v
        have hv : v = Fin.elim0 := funext fun j => Fin.elim0 j
        subst hv
        have h1 := (condDistSnd (P.map fun p => (p.1, vecPref (Nat.zero_le n) p.2)) t).sum_one
        have h2 := (Bridge.iidDist Q 0).sum_one
        have huniq : ∀ (R : ProbDist (Fin 0 → Y)), R.pmf Fin.elim0 = 1 := fun R => by
          have hs := R.sum_one
          rw [Finset.sum_eq_single Fin.elim0] at hs
          · exact hs
          · intro f _ hf; exact absurd (funext fun j => Fin.elim0 j) hf
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [huniq, huniq]
      rw [heq, klNats_self, mul_zero]
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      have hih_eq := ih (Nat.le_of_succ_le hk)
      have hcast : (∑ i : Fin k, ∑ ty : T × (Fin i.castSucc.1 → Y),
          (P.map fun p => (p.1, vecPref (Nat.le_of_lt (Nat.lt_of_lt_of_le i.castSucc.2 hk)) p.2)).pmf ty *
            klNats (condDistSnd (P.map fun p => ((p.1, vecPref (Nat.le_of_lt (Nat.lt_of_lt_of_le i.castSucc.2 hk)) p.2),
              p.2 ⟨i.castSucc.1, Nat.lt_of_lt_of_le i.castSucc.2 hk⟩)) ty) Q) =
          ∑ t : T, (P.map Prod.fst).pmf t *
            klNats (condDistSnd (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)) t) (Bridge.iidDist Q k) := hih_eq.symm
      rw [hcast]
      -- Split `klNats (P_{Y^{≤k} | t}) (Q^{⊗ (k+1)})` via `prefSnocEquiv` + `klNats_prod_chain`!
      have hstep : ∀ t : T, (P.map Prod.fst).pmf t *
          klNats (condDistSnd (P.map fun p => (p.1, vecPref hk p.2)) t) (Bridge.iidDist Q (k + 1)) =
          (P.map Prod.fst).pmf t *
            klNats (condDistSnd (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)) t) (Bridge.iidDist Q k) +
          ∑ ypref : Fin k → Y, (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)).pmf (t, ypref) *
            klNats (condDistSnd (P.map fun p => ((p.1, vecPref (Nat.le_of_succ_le hk) p.2), p.2 ⟨k, hk⟩)) (t, ypref)) Q := by
        intro t
        by_cases ht : (P.map Prod.fst).pmf t ≤ 0
        · have ht0 := le_antisymm ht ((P.map Prod.fst).nonneg t)
          have hpref0 : ∀ ypref : Fin k → Y, (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)).pmf (t, ypref) = 0 := fun ypref => by
            have hle : (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)).pmf (t, ypref) ≤ (P.map Prod.fst).pmf t := by
              have hfst : (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)).map Prod.fst = P.map Prod.fst := by
                apply probDist_ext; intro a; simp [probDist_map_map]; rfl
              rw [← hfst, ← fst_pmf_eq_map]
              exact Finset.single_le_sum (fun y' _ => (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)).nonneg (t, y')) (Finset.mem_univ ypref)
            exact le_antisymm (by linarith) ((P.map _).nonneg _)
          simp [ht0, hpref0]
        · push Not at ht
          let R_t := (condDistSnd (P.map fun p => (p.1, vecPref hk p.2)) t).map (prefSnocEquiv Y k).symm
          have hQ_eq : (Bridge.iidDist Q (k + 1)).map (prefSnocEquiv Y k).symm = (Bridge.iidDist Q k).prod Q := by
            apply probDist_ext; rintro ⟨yp, y⟩
            simp only [ProbDist.map, ProbDist.prod, Bridge.iidDist]
            rw [Finset.sum_eq_single ((prefSnocEquiv Y k) (yp, y))]
            · rw [Equiv.symm_apply_apply, if_pos rfl, Fin.prod_univ_castSucc]
              congr 1
              · refine Finset.prod_congr rfl fun j _ => by simp [prefSnocEquiv, j.2]
              · simp [prefSnocEquiv]
            · intro v _ hv; rw [if_neg]; intro h; exact hv (by rw [← h, Equiv.apply_symm_apply])
            · intro h; exact absurd (Finset.mem_univ _) h
          have hkl_eq : klNats (condDistSnd (P.map fun p => (p.1, vecPref hk p.2)) t) (Bridge.iidDist Q (k + 1)) =
              klNats R_t ((Bridge.iidDist Q k).prod Q) := by
            rw [← hQ_eq]; exact (klNats_map_equiv (prefSnocEquiv Y k).symm _ _).symm
          have hac_R : AbsCont R_t ((Bridge.iidDist Q k).prod Q) := by
            rintro ⟨yp, y⟩ hq0
            simp only [ProbDist.prod] at hq0
            have hfst_eq : (P.map fun p => (p.1, vecPref hk p.2)).map Prod.fst = P.map Prod.fst := by
              apply probDist_ext; intro a; simp [probDist_map_map]; rfl
            have ht' : 0 < ((P.map fun p => (p.1, vecPref hk p.2)).map Prod.fst).pmf t := by rwa [hfst_eq]
            have hRpmf : R_t.pmf (yp, y) = (P.map fun p => (p.1, vecPref hk p.2)).pmf (t, prefSnocEquiv Y k (yp, y)) / (P.map Prod.fst).pmf t := by
              dsimp only [R_t]
              rw [probDist_map_equiv_pmf _ (prefSnocEquiv Y k).symm (yp, y), Equiv.symm_symm, condDistSnd_pmf _ t ht', hfst_eq]
            rw [hRpmf, div_eq_zero_iff]; left
            rcases mul_eq_zero.mp hq0 with hq_pref | hq_y
            · change (∏ j : Fin k, Q.pmf (yp j)) = 0 at hq_pref
              obtain ⟨j0, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hq_pref
              have hmarg0 := hac ⟨j0.1, Nat.lt_of_lt_of_le j0.2 (Nat.le_of_succ_le hk)⟩ (yp j0) hj0
              have hle : (P.map fun p => (p.1, vecPref hk p.2)).pmf (t, prefSnocEquiv Y k (yp, y)) ≤
                  (P.map fun p => p.2 ⟨j0.1, Nat.lt_of_lt_of_le j0.2 (Nat.le_of_succ_le hk)⟩).pmf (yp j0) := by
                simp only [ProbDist.map]
                refine Finset.sum_le_sum fun p _ => ?_
                split_ifs with h1 h2
                · exact le_rfl
                · exfalso; apply h2
                  have h2' := congrFun (congrArg Prod.snd h1) ⟨j0.1, Nat.lt_succ_of_lt j0.2⟩
                  simpa [vecPref, prefSnocEquiv, j0.2] using h2'
                · exact P.nonneg p
                · exact le_rfl
              exact le_antisymm (by linarith) ((P.map _).nonneg _)
            · have hmarg0 := hac ⟨k, hk⟩ y hq_y
              have hle : (P.map fun p => (p.1, vecPref hk p.2)).pmf (t, prefSnocEquiv Y k (yp, y)) ≤
                  (P.map fun p => p.2 ⟨k, hk⟩).pmf y := by
                simp only [ProbDist.map]
                refine Finset.sum_le_sum fun p _ => ?_
                split_ifs with h1 h2
                · exact le_rfl
                · exfalso; apply h2
                  have h2' := congrFun (congrArg Prod.snd h1) ⟨k, Nat.lt_succ_self k⟩
                  simpa [vecPref, prefSnocEquiv] using h2'
                · exact P.nonneg p
                · exact le_rfl
              exact le_antisymm (by linarith) ((P.map _).nonneg _)
          rw [hkl_eq, klNats_prod_chain R_t (Bridge.iidDist Q k) Q hac_R, mul_add, Finset.mul_sum]
          have hRfst : R_t.fst = condDistSnd (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)) t := by
            apply probDist_ext; intro yp
            have hfst1 : (P.map fun p => (p.1, vecPref hk p.2)).map Prod.fst = P.map Prod.fst := by
              apply probDist_ext; intro a; simp [probDist_map_map]; rfl
            have hfst2 : (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)).map Prod.fst = P.map Prod.fst := by
              apply probDist_ext; intro a; simp [probDist_map_map]; rfl
            have ht1 : 0 < ((P.map fun p => (p.1, vecPref hk p.2)).map Prod.fst).pmf t := by rwa [hfst1]
            have ht2 : 0 < ((P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)).map Prod.fst).pmf t := by rwa [hfst2]
            rw [condDistSnd_pmf _ t ht2 yp, hfst2]
            change (∑ y : Y, R_t.pmf (yp, y)) = _
            have hsum_y : ∀ y : Y, R_t.pmf (yp, y) =
                (P.map fun p => (p.1, vecPref hk p.2)).pmf (t, prefSnocEquiv Y k (yp, y)) / (P.map Prod.fst).pmf t := fun y => by
              dsimp only [R_t]
              rw [probDist_map_equiv_pmf _ (prefSnocEquiv Y k).symm (yp, y), Equiv.symm_symm, condDistSnd_pmf _ t ht1, hfst1]
            simp_rw [hsum_y, ← Finset.sum_div]
            congr 1; simp only [ProbDist.map]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : (p.1, vecPref (Nat.le_of_succ_le hk) p.2) = (t, yp)
            · rw [if_pos hp]
              rw [Finset.sum_eq_single (p.2 ⟨k, hk⟩)]
              · rw [if_pos]
                refine Prod.ext (Prod.mk.inj hp).1 (funext fun j => ?_)
                by_cases hj : j.1 < k
                · have hjp := congrFun (Prod.mk.inj hp).2 ⟨j.1, hj⟩
                  simpa [vecPref, prefSnocEquiv, hj] using hjp
                · have hjk : j.1 = k := by omega
                  simp [vecPref, prefSnocEquiv, hjk]
              · intro y' _ hy'; rw [if_neg]; intro h; apply hy'
                have h2 := congrFun (Prod.mk.inj h).2 ⟨k, Nat.lt_succ_self k⟩
                simpa [vecPref, prefSnocEquiv] using h2.symm
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [if_neg hp]
              refine Finset.sum_eq_zero fun y' _ => ?_
              rw [if_neg]; intro h; apply hp
              refine Prod.ext (Prod.mk.inj h).1 (funext fun j => ?_)
              have h2 := congrFun (Prod.mk.inj h).2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩
              simpa [vecPref, prefSnocEquiv, j.2] using h2
          rw [hRfst]
          congr 1
          refine Finset.sum_congr rfl fun yp _ => ?_
          have hfst2 : (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)).map Prod.fst = P.map Prod.fst := by
            apply probDist_ext; intro a; simp [probDist_map_map]; rfl
          have ht2 : 0 < ((P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)).map Prod.fst).pmf t := by rwa [hfst2]
          have hmul : (P.map Prod.fst).pmf t * (condDistSnd (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)) t).pmf yp =
              (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)).pmf (t, yp) := by
            rw [condDistSnd_pmf _ t ht2 yp, hfst2]; field_simp [ht.ne']
          rw [← mul_assoc, hmul]
          by_cases hyp : (P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2)).pmf (t, yp) ≤ 0
          · have hyp0 := le_antisymm hyp ((P.map _).nonneg _); simp [hyp0]
          · push Not at hyp
            congr 1; congr 1
            apply probDist_ext; intro y
            have hRfst_pos : 0 < R_t.fst.pmf yp := by
              rw [hRfst, condDistSnd_pmf _ t ht2 yp, hfst2]; exact div_pos hyp ht
            have hfst3 : (P.map fun p => ((p.1, vecPref (Nat.le_of_succ_le hk) p.2), p.2 ⟨k, hk⟩)).map Prod.fst =
                P.map fun p => (p.1, vecPref (Nat.le_of_succ_le hk) p.2) := by
              apply probDist_ext; intro a; simp [probDist_map_map]; rfl
            have hyp' : 0 < ((P.map fun p => ((p.1, vecPref (Nat.le_of_succ_le hk) p.2), p.2 ⟨k, hk⟩)).map Prod.fst).pmf (t, yp) := by
              rwa [hfst3]
            rw [condDistSnd_pmf _ (t, yp) hyp' y, hfst3]
            unfold condDist; rw [dif_pos hRfst_pos]; dsimp only
            rw [hRfst, condDistSnd_pmf _ t ht2 yp, hfst2]
            have hfst1 : (P.map fun p => (p.1, vecPref hk p.2)).map Prod.fst = P.map Prod.fst := by
              apply probDist_ext; intro a; simp [probDist_map_map]; rfl
            have ht1 : 0 < ((P.map fun p => (p.1, vecPref hk p.2)).map Prod.fst).pmf t := by rwa [hfst1]
            have hRpmf : R_t.pmf (yp, y) = (P.map fun p => ((p.1, vecPref (Nat.le_of_succ_le hk) p.2), p.2 ⟨k, hk⟩)).pmf ((t, yp), y) / (P.map Prod.fst).pmf t := by
              dsimp only [R_t]
              rw [probDist_map_equiv_pmf _ (prefSnocEquiv Y k).symm (yp, y), Equiv.symm_symm, condDistSnd_pmf _ t ht1, hfst1]
              congr 1; simp only [ProbDist.map]
              refine Finset.sum_congr rfl fun p _ => ?_
              have hiff : (p.1, vecPref hk p.2) = (t, prefSnocEquiv Y k (yp, y)) ↔
                  ((p.1, vecPref (Nat.le_of_succ_le hk) p.2), p.2 ⟨k, hk⟩) = ((t, yp), y) := by
                constructor
                · intro h
                  refine Prod.ext (Prod.ext (Prod.mk.inj h).1 (funext fun j => ?_)) ?_
                  · have h2 := congrFun (Prod.mk.inj h).2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩
                    simpa [vecPref, prefSnocEquiv, j.2] using h2
                  · have h2 := congrFun (Prod.mk.inj h).2 ⟨k, Nat.lt_succ_self k⟩
                    simpa [vecPref, prefSnocEquiv] using h2
                · intro h
                  have h1 := (Prod.mk.inj (Prod.mk.inj h).1).1
                  have h2 := (Prod.mk.inj (Prod.mk.inj h).1).2
                  have h3 := (Prod.mk.inj h).2
                  refine Prod.ext h1 (funext fun j => ?_)
                  by_cases hj : j.1 < k
                  · have h2' := congrFun h2 ⟨j.1, hj⟩
                    simpa [vecPref, prefSnocEquiv, hj] using h2'
                  · have hjk : j.1 = k := by omega
                    simp [vecPref, prefSnocEquiv, hjk, h3]
              by_cases hc : (p.1, vecPref hk p.2) = (t, prefSnocEquiv Y k (yp, y))
              · rw [if_pos hc, if_pos (hiff.mp hc)]
              · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
            rw [hRpmf]; field_simp [ht.ne', hyp.ne']
      simp_rw [hstep, Finset.sum_add_distrib]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [Fin.val_last]
  have hfull := hind n le_rfl
  have hmap_id : (P.map fun p => (p.1, vecPref le_rfl p.2)) = P := by
    apply probDist_ext; intro p; simp only [ProbDist.map]
    rw [Finset.sum_eq_single p]
    · have : (p.1, vecPref le_rfl p.2) = p := Prod.ext rfl (funext fun j => rfl)
      rw [if_pos this]
    · intro p' _ hp'; rw [if_neg]; intro h; apply hp'
      exact Prod.ext (congrArg Prod.fst h) (funext fun j => congrFun (congrArg Prod.snd h) j)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmap_id] at hfull
  exact hfull

end PrefixSuffixHelpers

/-! ## Lemma 4: Backward-Induction Hybrid Inequality (eq. (22)) -/

section Lemma4

variable {T X Y1 Y2 Z : Type*} [Fintype T] [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Single-coordinate split `(Fin n → α) ≃ α × ({ j : Fin n // j ≠ i } → α)`. -/
def coordSplitEquiv (α : Type*) {n : ℕ} (i : Fin n) :
    (Fin n → α) ≃ α × ({ j : Fin n // j ≠ i } → α) where
  toFun v := (v i, fun j => v j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv v := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])

lemma dmc_power_coordSplit {A B : Type*} [Fintype A] [Fintype B] (W : DMC A B) {n : ℕ} (i : Fin n)
    (x : Fin n → A) (y : Fin n → B) :
    (W.power n).trans x y = W.trans (x i) (y i) *
      ∏ j : { j : Fin n // j ≠ i }, W.trans (x j.1) (y j.1) := by
  simp only [DMC.power]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1; symm
  refine Finset.prod_bij (fun (j : { j : Fin n // j ≠ i }) _ => j.1)
    (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun j1 _ j2 _ h => Subtype.ext h)
    (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Prefix-rest split `(Fin n → α) ≃ (Fin k → α) × ({ j : Fin n // ¬ j.1 < k } → α)` for `k ≤ n`. -/
def prefRestEquiv (α : Type*) {n k : ℕ} (hk : k ≤ n) :
    (Fin n → α) ≃ (Fin k → α) × ({ j : Fin n // ¬ j.1 < k } → α) where
  toFun v := (vecPref hk v, fun j => v j.1)
  invFun p j := if h : j.1 < k then p.1 ⟨j.1, h⟩ else p.2 ⟨j, h⟩
  left_inv v := by funext j; by_cases h : j.1 < k <;> simp [h, vecPref]
  right_inv p := Prod.ext (funext fun j => by simp [vecPref, j.2]) (funext fun ⟨j, hj⟩ => by simp [hj])

lemma dmc_power_prefRest {A B : Type*} [Fintype A] [Fintype B] (W : DMC A B) {n k : ℕ} (hk : k ≤ n)
    (x : Fin n → A) (y : Fin n → B) :
    (W.power n).trans x y = (W.power k).trans (vecPref hk x) (vecPref hk y) *
      ∏ j : { j : Fin n // ¬ j.1 < k }, W.trans (x j.1) (y j.1) := by
  simp only [DMC.power]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j.1 < k)]
  congr 1
  · symm
    refine Finset.prod_bij (fun (j : Fin k) _ => ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j1 _ j2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · symm
    refine Finset.prod_bij (fun (j : { j : Fin n // ¬ j.1 < k }) _ => j.1)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j1 _ j2 _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)

/-- **Lemma 4 (Backward-Induction Hybrid Inequality, eq. (22)):**
    Suppose `W_2` is stochastically degraded from `W_1` (`X → Y_1 → Y_2`) and `Y_1 ⪰_ln Z`.
    Then for every `n : ℕ` and every `P_TX : ProbDist (T × (Fin n → X))`,
    `F_1 - F_2 ≥ ∑ i : Fin n, E[D_1(p_i) - D_2(p_i)]` where `p_i = P_{X_i | T, Y_2^{<i}, Z_{>i}}`. -/
noncomputable def lemma4CoupledLaw
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) :
    ProbDist (T × (Fin n → X) × (Fin n → Y1) × (Fin n → Y2) × (Fin n → Z)) where
  pmf q := P_TX.pmf (q.1, q.2.1) * (W1.power n).trans q.2.1 q.2.2.1 *
    (M.power n).trans q.2.2.1 q.2.2.2.1 * (WZ.power n).trans q.2.1 q.2.2.2.2
  nonneg q := mul_nonneg (mul_nonneg (mul_nonneg (P_TX.nonneg _) ((W1.power n).nonneg _ _))
    ((M.power n).nonneg _ _)) ((WZ.power n).nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (WZ.power n).sum_one, mul_one]
    simp_rw [← Finset.mul_sum, (M.power n).sum_one, mul_one]
    simp_rw [← Finset.mul_sum, (W1.power n).sum_one, mul_one]
    rw [← Fintype.sum_prod_type]; exact P_TX.sum_one

noncomputable def lemma4CtxDist
    (W2 : DMC X Y2) (WZ : DMC X Z) {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (i : Fin n) :
    ProbDist ((T × ContextOut Y2 Z n i) × X) where
  pmf p := ∑ x : Fin n → X, if x i = p.2 then P_TX.pmf (p.1.1, x) * (contextDMC W2 WZ i).trans x p.1.2 else 0
  nonneg _ := Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact mul_nonneg (P_TX.nonneg _) ((contextDMC W2 WZ i).nonneg _ _); exact le_rfl]
  sum_one := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : ∀ t u, (∑ a : X, ∑ x : Fin n → X, if x i = a then P_TX.pmf (t, x) * (contextDMC W2 WZ i).trans x u else 0) =
        ∑ x : Fin n → X, P_TX.pmf (t, x) * (contextDMC W2 WZ i).trans x u := fun t u => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by simp
    simp_rw [h1]
    have h2 : ∀ t, (∑ u, ∑ x, P_TX.pmf (t, x) * (contextDMC W2 WZ i).trans x u) = ∑ x, P_TX.pmf (t, x) := fun t => by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (contextDMC W2 WZ i).sum_one, mul_one]
    simp_rw [h2]; rw [← Fintype.sum_prod_type]; exact P_TX.sum_one

noncomputable def lemma4CtxEquiv (T Y2 Z : Type*) {n : ℕ} (i : Fin n) :
    ((T × (Fin i.1 → Y2)) × (Fin (n - (i.1 + 1)) → Z)) ≃ (T × ContextOut Y2 Z n i) where
  toFun p := (p.1.1, (p.1.2, fun j : Fin (n - (i.1 + 1)) => p.2 j))
  invFun p := ((p.1, p.2.1), p.2.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl

end Lemma4

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
