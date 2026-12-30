import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.ImpossibilityOuterBoundHelpers
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.CsiszarSum

/-!
# Single-Letterization Helper for Theorem 5(a) (`k_degraded_outer_bound`)

Defines the extended code distribution `extCodeJoint W WJ code` (coupling `code.joint W` with
`J^n` drawn independently from `(chJ W WJ)^n` given `X^n`) and proves the per-coordinate
Csiszár-sum single-letterization bound `single_letter_csiszar_bound`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-- Extended code distribution coupling `code.joint W` with `J^n ~ (chJ W WJ)^n(· | X^n)`. -/
noncomputable def extCodeJoint {X Y₁ Y₂ J : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J)
    {M₁ M₂ n : ℕ} (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    ProbDist (((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) × (Fin n → J)) where
  pmf z := (code.joint W).pmf z.1 * ((chJ W WJ).power n).trans z.1.2.1 z.2
  nonneg z := mul_nonneg ((code.joint W).nonneg z.1) (((chJ W WJ).power n).nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ((chJ W WJ).power n).sum_one, mul_one]
    exact (code.joint W).sum_one

/-- Per-coordinate Csiszár-sum single-letterization bound for `extCodeJoint W WJ code`. -/
lemma single_letter_csiszar_bound {X Y₁ Y₂ J : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J)
    {M₁ M₂ n : ℕ} (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n)
    (i : Fin n) :
    let J0 := code.joint W
    let Jext := extCodeJoint W WJ code
    let P_MYJ : ProbDist (Fin M₂ × (Fin n → Y₂) × (Fin n → J)) :=
      Jext.map fun z => (z.1.1.2, fun k => (z.1.2.2 k).2, z.2)
    let PXi : Fin n → ProbDist X := fun k => J0.map fun z => z.2.1 k
    ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
      (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧ (∀ x, ∑ l, w l * (q l).pmf x = (PXi i).pmf x) ∧
      condMutualInfo (P_MYJ.map fun t => (t.1, t.2.1 i, (suffixVec i t.2.1, prefixVec i t.2.2))) -
      condMutualInfo (P_MYJ.map fun t => (t.1, t.2.2 i, (suffixVec i t.2.1, prefixVec i t.2.2))) ≤
      ∑ l, w l * GJFunc W WJ (q l) := by
  classical
  intro J0 Jext P_MYJ PXi
  let Wtype := (Fin (n - 1 - i.1) → Y₂) × (Fin i.1 → J)
  let wOf : (((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) × (Fin n → J)) → Wtype :=
    fun z => (suffixVec i (fun k => (z.1.2.2 k).2), prefixVec i z.2)
  let Qi : ProbDist (Wtype × Fin M₂ × X) := Jext.map fun z => (wOf z, z.1.1.2, z.1.2.1 i)
  -- Helper: splitting coordinate i out of Fin n → Y₁ × Y₂
  have hfactor_y : ∀ (x : Fin n → X) (w1 : Fin (n - 1 - i.1) → Y₂) (y2i : Y₂),
      ∑ y : Fin n → Y₁ × Y₂, (if (y i).2 = y2i ∧ suffixVec i (fun k => (y k).2) = w1 then
        ∏ k : Fin n, W.trans (x k) (y k) else 0) =
      (∑ y : Fin n → Y₁ × Y₂, if suffixVec i (fun k => (y k).2) = w1 then
        ∏ k : Fin n, W.trans (x k) (y k) else 0) * (marginalSnd W).trans (x i) y2i := by
    intro x w1 y2i
    let e : (Fin n → Y₁ × Y₂) ≃ (Y₁ × Y₂) × ({ k : Fin n // k ≠ i } → Y₁ × Y₂) :=
      { toFun := fun y => (y i, fun k => y k.1)
        invFun := fun p k => if h : k = i then p.1 else p.2 ⟨k, h⟩
        left_inv := fun y => funext fun k => by dsimp only; by_cases h : k = i <;> simp [h]
        right_inv := fun p => Prod.ext (by simp) (funext fun k => by simp [k.2]) }
    have hsuf_indep : ∀ p : (Y₁ × Y₂) × ({ k : Fin n // k ≠ i } → Y₁ × Y₂),
        suffixVec i (fun k => (e.symm p k).2) = fun r => (p.2 ⟨⟨i.1 + 1 + r.1, by omega⟩, by
          intro h; have := congr_arg Fin.val h; dsimp only at this; omega⟩).2 := fun p => by
      funext r; simp only [suffixVec, e, Equiv.coe_fn_symm_mk]
      have hne : (⟨i.1 + 1 + r.1, by omega⟩ : Fin n) ≠ i := by
        intro h; have := congr_arg Fin.val h; dsimp only at this; omega
      simp [hne]
    have hprod_split : ∀ p : (Y₁ × Y₂) × ({ k : Fin n // k ≠ i } → Y₁ × Y₂),
        ∏ k : Fin n, W.trans (x k) (e.symm p k) =
        W.trans (x i) p.1 * ∏ k : { k : Fin n // k ≠ i }, W.trans (x k.1) (p.2 k) := fun p => by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => W.trans (x k) (e.symm p k)) (Finset.mem_univ i)]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun k hk => (⟨k, (Finset.mem_erase.1 hk).1⟩ : { k : Fin n // k ≠ i }))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun k _ => ⟨k.1, Finset.mem_erase.2 ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
          (fun k hk => by simp [e, (Finset.mem_erase.1 hk).1])
    have hsum1 : ∑ y : Fin n → Y₁ × Y₂, (if (y i).2 = y2i ∧ suffixVec i (fun k => (y k).2) = w1 then
          ∏ k : Fin n, W.trans (x k) (y k) else 0) =
        ∑ p : (Y₁ × Y₂) × ({ k : Fin n // k ≠ i } → Y₁ × Y₂),
          (if p.1.2 = y2i ∧ suffixVec i (fun k => (e.symm p k).2) = w1 then
            W.trans (x i) p.1 * ∏ k : { k : Fin n // k ≠ i }, W.trans (x k.1) (p.2 k) else 0) :=
      Fintype.sum_equiv e _ _ (fun y => by rw [← hprod_split (e y), e.symm_apply_apply]; rfl)
    have hsum2 : ∑ y : Fin n → Y₁ × Y₂, (if suffixVec i (fun k => (y k).2) = w1 then
          ∏ k : Fin n, W.trans (x k) (y k) else 0) =
        ∑ p : (Y₁ × Y₂) × ({ k : Fin n // k ≠ i } → Y₁ × Y₂),
          (if suffixVec i (fun k => (e.symm p k).2) = w1 then
            W.trans (x i) p.1 * ∏ k : { k : Fin n // k ≠ i }, W.trans (x k.1) (p.2 k) else 0) :=
      Fintype.sum_equiv e _ _ (fun y => by rw [← hprod_split (e y), e.symm_apply_apply])
    rw [hsum1, hsum2, Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp_rw [hsuf_indep]
    conv_rhs => rw [Finset.sum_comm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun prest _ => ?_
    by_cases hw : (fun r : Fin (n - 1 - i.1) => (prest ⟨⟨i.1 + 1 + r.1, by omega⟩, by
        intro h; have := congr_arg Fin.val h; dsimp only at this; omega⟩).2) = w1
    · simp only [hw, and_true, ↓reduceIte, ← Finset.sum_mul, W.sum_one, one_mul, marginalSnd]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y2i]
      · simp only [↓reduceIte, ← Finset.sum_mul, mul_comm]
      · intro y2' _ hy2'; refine Finset.sum_eq_zero fun y1 _ => by simp [hy2']
      · simp
    · simp [hw]
  -- Helper: splitting coordinate i out of Fin n → J
  have hfactor_j : ∀ (x : Fin n → X) (w2 : Fin i.1 → J) (ji : J),
      ∑ jn : Fin n → J, (if jn i = ji ∧ prefixVec i jn = w2 then
        ∏ k : Fin n, (chJ W WJ).trans (x k) (jn k) else 0) =
      (∑ jn : Fin n → J, if prefixVec i jn = w2 then
        ∏ k : Fin n, (chJ W WJ).trans (x k) (jn k) else 0) * (chJ W WJ).trans (x i) ji := by
    intro x w2 ji
    let e : (Fin n → J) ≃ J × ({ k : Fin n // k ≠ i } → J) :=
      { toFun := fun jn => (jn i, fun k => jn k.1)
        invFun := fun p k => if h : k = i then p.1 else p.2 ⟨k, h⟩
        left_inv := fun jn => funext fun k => by dsimp only; by_cases h : k = i <;> simp [h]
        right_inv := fun p => Prod.ext (by simp) (funext fun k => by simp [k.2]) }
    have hpre_indep : ∀ p : J × ({ k : Fin n // k ≠ i } → J),
        prefixVec i (e.symm p) = fun r => p.2 ⟨⟨r.1, lt_trans r.2 i.2⟩, by
          intro h; have := congr_arg Fin.val h; dsimp only at this; omega⟩ := fun p => by
      funext r; simp only [prefixVec, e, Equiv.coe_fn_symm_mk]
      have hne : (⟨r.1, lt_trans r.2 i.2⟩ : Fin n) ≠ i := by
        intro h; have := congr_arg Fin.val h; dsimp only at this; omega
      simp [hne]
    have hprod_split : ∀ p : J × ({ k : Fin n // k ≠ i } → J),
        ∏ k : Fin n, (chJ W WJ).trans (x k) (e.symm p k) =
        (chJ W WJ).trans (x i) p.1 * ∏ k : { k : Fin n // k ≠ i }, (chJ W WJ).trans (x k.1) (p.2 k) := fun p => by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => (chJ W WJ).trans (x k) (e.symm p k)) (Finset.mem_univ i)]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun k hk => (⟨k, (Finset.mem_erase.1 hk).1⟩ : { k : Fin n // k ≠ i }))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun k _ => ⟨k.1, Finset.mem_erase.2 ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
          (fun k hk => by simp [e, (Finset.mem_erase.1 hk).1])
    have hsum1 : ∑ jn : Fin n → J, (if jn i = ji ∧ prefixVec i jn = w2 then
          ∏ k : Fin n, (chJ W WJ).trans (x k) (jn k) else 0) =
        ∑ p : J × ({ k : Fin n // k ≠ i } → J),
          (if p.1 = ji ∧ prefixVec i (e.symm p) = w2 then
            (chJ W WJ).trans (x i) p.1 * ∏ k : { k : Fin n // k ≠ i }, (chJ W WJ).trans (x k.1) (p.2 k) else 0) :=
      Fintype.sum_equiv e _ _ (fun jn => by rw [← hprod_split (e jn), e.symm_apply_apply]; rfl)
    have hsum2 : ∑ jn : Fin n → J, (if prefixVec i jn = w2 then
          ∏ k : Fin n, (chJ W WJ).trans (x k) (jn k) else 0) =
        ∑ p : J × ({ k : Fin n // k ≠ i } → J),
          (if prefixVec i (e.symm p) = w2 then
            (chJ W WJ).trans (x i) p.1 * ∏ k : { k : Fin n // k ≠ i }, (chJ W WJ).trans (x k.1) (p.2 k) else 0) :=
      Fintype.sum_equiv e _ _ (fun jn => by rw [← hprod_split (e jn), e.symm_apply_apply])
    rw [hsum1, hsum2, Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp_rw [hpre_indep]
    conv_rhs => rw [Finset.sum_comm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun prest _ => ?_
    by_cases hw : (fun r : Fin i.1 => prest ⟨⟨r.1, lt_trans r.2 i.2⟩, by
        intro h; have := congr_arg Fin.val h; dsimp only at this; omega⟩) = w2
    · simp only [hw, and_true, ↓reduceIte, ← Finset.sum_mul, (chJ W WJ).sum_one, one_mul]
      rw [Finset.sum_eq_single ji]; · simp [mul_comm]
      · intro j' _ hj'; simp [hj']
      · simp
    · simp [hw]
  -- Exact marginal identities for Y₂_i and J_i given (W_i, M₂, X_i)
  let Q2 : ProbDist (Wtype × Fin M₂ × Y₂) :=
    ((dmcPrecomp (marginalSnd W) (fun t : Wtype × Fin M₂ × X => t.2.2)).joint Qi).map fun z => (z.1.1, z.1.2.1, z.2)
  let QJ : ProbDist (Wtype × Fin M₂ × J) :=
    ((dmcPrecomp (chJ W WJ) (fun t : Wtype × Fin M₂ × X => t.2.2)).joint Qi).map fun z => (z.1.1, z.1.2.1, z.2)
  have hQ2_pmf : ∀ wi m2 y2i, Q2.pmf (wi, m2, y2i) =
      (P_MYJ.map fun t => (t.1, t.2.1 i, (suffixVec i t.2.1, prefixVec i t.2.2))).pmf (m2, y2i, wi) := fun wi m2 y2i => by
    unfold P_MYJ; rw [map_comp_eq]
    simp only [Q2, ProbDist.map, Function.comp_def, DMC.joint, dmcPrecomp, Qi, Jext, extCodeJoint, J0, RandBCCode.joint, DMC.power]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single wi]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single m2]
      · have hrhs : ∑ xi : X, ∑ y2' : Y₂,
            (if (wi, m2, y2') = (wi, m2, y2i) then
              (∑ z : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) × (Fin n → J),
                if (wOf z, z.1.1.2, z.1.2.1 i) = (wi, m2, xi) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1.1 z.1.1.2).pmf z.1.2.1 * (∏ k, W.trans (z.1.2.1 k) (z.1.2.2 k)) *
                    ∏ k, (chJ W WJ).trans (z.1.2.1 k) (z.2 k) else 0) * (marginalSnd W).trans xi y2' else 0) =
            ∑ z : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) × (Fin n → J),
              (if (wOf z, z.1.1.2) = (wi, m2) then
                1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1.1 z.1.1.2).pmf z.1.2.1 * (∏ k, W.trans (z.1.2.1 k) (z.1.2.2 k)) *
                  ∏ k, (chJ W WJ).trans (z.1.2.1 k) (z.2 k) else 0) * (marginalSnd W).trans (z.1.2.1 i) y2i := by
          have h1 : ∀ xi : X, ∑ y2' : Y₂, (if (wi, m2, y2') = (wi, m2, y2i) then
              (∑ z : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) × (Fin n → J),
                if (wOf z, z.1.1.2, z.1.2.1 i) = (wi, m2, xi) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1.1 z.1.1.2).pmf z.1.2.1 * (∏ k, W.trans (z.1.2.1 k) (z.1.2.2 k)) *
                    ∏ k, (chJ W WJ).trans (z.1.2.1 k) (z.2 k) else 0) * (marginalSnd W).trans xi y2' else 0) =
              (∑ z : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) × (Fin n → J),
                if (wOf z, z.1.1.2, z.1.2.1 i) = (wi, m2, xi) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1.1 z.1.1.2).pmf z.1.2.1 * (∏ k, W.trans (z.1.2.1 k) (z.1.2.2 k)) *
                    ∏ k, (chJ W WJ).trans (z.1.2.1 k) (z.2 k) else 0) * (marginalSnd W).trans xi y2i := fun xi => by
            rw [Finset.sum_eq_single y2i]; simp; intro y' _ hy'; simp [hy']; simp
          simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single (z.1.2.1 i)]
          · by_cases h : wOf z = wi ∧ z.1.1.2 = m2 <;> simp [h]
          · intro xi _ hxi; by_cases hc : (wOf z, z.1.1.2, z.1.2.1 i) = (wi, m2, xi)
            · simp only [Prod.mk.injEq] at hc; exact (hxi hc.2.2.symm).elim
            · simp [hc]
          · simp
        rw [hrhs]
        -- Expand both sides over jn, m, x, y and apply hfactor_y
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun jn _ => ?_
        rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hmj : m.2 = m2 ∧ prefixVec i jn = wi.2
        · have hL : ∑ y : Fin n → Y₁ × Y₂, (if (m.2, (y i).2, suffixVec i (fun k => (y k).2), prefixVec i jn) = (m2, y2i, wi) then
              1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (∏ k, W.trans (x k) (y k)) *
                ∏ k, (chJ W WJ).trans (x k) (jn k) else 0) =
              (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * ∏ k, (chJ W WJ).trans (x k) (jn k)) *
              ∑ y : Fin n → Y₁ × Y₂, if (y i).2 = y2i ∧ suffixVec i (fun k => (y k).2) = wi.1 then ∏ k, W.trans (x k) (y k) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hc : (y i).2 = y2i ∧ suffixVec i (fun k => (y k).2) = wi.1
            · have hf : (m.2, (y i).2, suffixVec i (fun k => (y k).2), prefixVec i jn) = (m2, y2i, wi) :=
                Prod.ext hmj.1 (Prod.ext hc.1 (Prod.ext hc.2 hmj.2))
              rw [ite_eq_left hf, ite_eq_left hc]; ring
            · have hf : (m.2, (y i).2, suffixVec i (fun k => (y k).2), prefixVec i jn) ≠ (m2, y2i, wi) := fun h =>
                hc ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, congr_arg Prod.fst (Prod.mk.inj (Prod.mk.inj h).2).2⟩
              simp [hc, hf]
          have hR : ∑ y : Fin n → Y₁ × Y₂, (if (wOf ((m, x, y), jn), m.2) = (wi, m2) then
              1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (∏ k, W.trans (x k) (y k)) *
                ∏ k, (chJ W WJ).trans (x k) (jn k) else 0) * (marginalSnd W).trans (x i) y2i =
              (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * ∏ k, (chJ W WJ).trans (x k) (jn k)) *
              ((∑ y : Fin n → Y₁ × Y₂, if suffixVec i (fun k => (y k).2) = wi.1 then ∏ k, W.trans (x k) (y k) else 0) *
                (marginalSnd W).trans (x i) y2i) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hs : suffixVec i (fun k => (y k).2) = wi.1
            · have hw : wOf ((m, x, y), jn) = wi := Prod.ext hs hmj.2
              simp [hs, hw, hmj.1]; ring
            · have hw : wOf ((m, x, y), jn) ≠ wi := fun h => hs (congr_arg Prod.fst h)
              simp [hs, hw]
          rw [hL, hR, hfactor_y x wi.1 y2i]
        · refine Finset.sum_congr rfl fun y _ => ?_
          have h1 : (m.2, (y i).2, suffixVec i (fun k => (y k).2), prefixVec i jn) ≠ (m2, y2i, wi) := fun h =>
            hmj ⟨(Prod.mk.inj h).1, congr_arg Prod.snd (Prod.mk.inj (Prod.mk.inj h).2).2⟩
          have h2 : (wOf ((m, x, y), jn), m.2) ≠ (wi, m2) := fun h =>
            hmj ⟨(Prod.mk.inj h).2, congr_arg Prod.snd (Prod.mk.inj h).1⟩
          simp [h1, h2]
      · intro m2' _ hm2'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hm2']
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun mx _ => Finset.sum_eq_zero fun y' _ => by simp [hw']
    · simp
  have hQJ_pmf : ∀ wi m2 ji, QJ.pmf (wi, m2, ji) =
      (P_MYJ.map fun t => (t.1, t.2.2 i, (suffixVec i t.2.1, prefixVec i t.2.2))).pmf (m2, ji, wi) := fun wi m2 ji => by
    unfold P_MYJ; rw [map_comp_eq]
    simp only [QJ, ProbDist.map, Function.comp_def, DMC.joint, dmcPrecomp, Qi, Jext, extCodeJoint, J0, RandBCCode.joint, DMC.power]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single wi]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single m2]
      · have hrhs : ∑ xi : X, ∑ j' : J,
            (if (wi, m2, j') = (wi, m2, ji) then
              (∑ z : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) × (Fin n → J),
                if (wOf z, z.1.1.2, z.1.2.1 i) = (wi, m2, xi) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1.1 z.1.1.2).pmf z.1.2.1 * (∏ k, W.trans (z.1.2.1 k) (z.1.2.2 k)) *
                    ∏ k, (chJ W WJ).trans (z.1.2.1 k) (z.2 k) else 0) * (chJ W WJ).trans xi j' else 0) =
            ∑ z : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) × (Fin n → J),
              (if (wOf z, z.1.1.2) = (wi, m2) then
                1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1.1 z.1.1.2).pmf z.1.2.1 * (∏ k, W.trans (z.1.2.1 k) (z.1.2.2 k)) *
                  ∏ k, (chJ W WJ).trans (z.1.2.1 k) (z.2 k) else 0) * (chJ W WJ).trans (z.1.2.1 i) ji := by
          have h1 : ∀ xi : X, ∑ j' : J, (if (wi, m2, j') = (wi, m2, ji) then
              (∑ z : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) × (Fin n → J),
                if (wOf z, z.1.1.2, z.1.2.1 i) = (wi, m2, xi) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1.1 z.1.1.2).pmf z.1.2.1 * (∏ k, W.trans (z.1.2.1 k) (z.1.2.2 k)) *
                    ∏ k, (chJ W WJ).trans (z.1.2.1 k) (z.2 k) else 0) * (chJ W WJ).trans xi j' else 0) =
              (∑ z : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) × (Fin n → J),
                if (wOf z, z.1.1.2, z.1.2.1 i) = (wi, m2, xi) then
                  1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1.1 z.1.1.2).pmf z.1.2.1 * (∏ k, W.trans (z.1.2.1 k) (z.1.2.2 k)) *
                    ∏ k, (chJ W WJ).trans (z.1.2.1 k) (z.2 k) else 0) * (chJ W WJ).trans xi ji := fun xi => by
            rw [Finset.sum_eq_single ji]; simp; intro j' _ hj'; simp [hj']; simp
          simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single (z.1.2.1 i)]
          · by_cases h : wOf z = wi ∧ z.1.1.2 = m2 <;> simp [h]
          · intro xi _ hxi; by_cases hc : (wOf z, z.1.1.2, z.1.2.1 i) = (wi, m2, xi)
            · simp only [Prod.mk.injEq] at hc; exact (hxi hc.2.2.symm).elim
            · simp [hc]
          · simp
        rw [hrhs]
        rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ⟨m, x, y⟩ _ => ?_
        by_cases hmy : m.2 = m2 ∧ suffixVec i (fun k => (y k).2) = wi.1
        · have hL : ∑ jn : Fin n → J, (if (m.2, jn i, suffixVec i (fun k => (y k).2), prefixVec i jn) = (m2, ji, wi) then
              1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (∏ k, W.trans (x k) (y k)) *
                ∏ k, (chJ W WJ).trans (x k) (jn k) else 0) =
              (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * ∏ k, W.trans (x k) (y k)) *
              ∑ jn : Fin n → J, if jn i = ji ∧ prefixVec i jn = wi.2 then ∏ k, (chJ W WJ).trans (x k) (jn k) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun jn _ => ?_
            by_cases hc : jn i = ji ∧ prefixVec i jn = wi.2
            · have hf : (m.2, jn i, suffixVec i (fun k => (y k).2), prefixVec i jn) = (m2, ji, wi) :=
                Prod.ext hmy.1 (Prod.ext hc.1 (Prod.ext hmy.2 hc.2))
              rw [ite_eq_left hf, ite_eq_left hc]
            · have hf : (m.2, jn i, suffixVec i (fun k => (y k).2), prefixVec i jn) ≠ (m2, ji, wi) := fun h =>
                hc ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, congr_arg Prod.snd (Prod.mk.inj (Prod.mk.inj h).2).2⟩
              simp [hc, hf]
          have hR : ∑ jn : Fin n → J, (if (wOf ((m, x, y), jn), m.2) = (wi, m2) then
              1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * (∏ k, W.trans (x k) (y k)) *
                ∏ k, (chJ W WJ).trans (x k) (jn k) else 0) * (chJ W WJ).trans (x i) ji =
              (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x * ∏ k, W.trans (x k) (y k)) *
              ((∑ jn : Fin n → J, if prefixVec i jn = wi.2 then ∏ k, (chJ W WJ).trans (x k) (jn k) else 0) *
                (chJ W WJ).trans (x i) ji) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun jn _ => ?_
            by_cases hp : prefixVec i jn = wi.2
            · have hw : wOf ((m, x, y), jn) = wi := Prod.ext hmy.2 hp
              simp [hp, hw, hmy.1]; ring
            · have hw : wOf ((m, x, y), jn) ≠ wi := fun h => hp (congr_arg Prod.snd h)
              simp [hp, hw]
          rw [hL, hR, hfactor_j x wi.2 ji]
        · refine Finset.sum_congr rfl fun jn _ => ?_
          have h1 : (m.2, jn i, suffixVec i (fun k => (y k).2), prefixVec i jn) ≠ (m2, ji, wi) := fun h =>
            hmy ⟨(Prod.mk.inj h).1, congr_arg Prod.fst (Prod.mk.inj (Prod.mk.inj h).2).2⟩
          have h2 : (wOf ((m, x, y), jn), m.2) ≠ (wi, m2) := fun h =>
            hmy ⟨(Prod.mk.inj h).2, congr_arg Prod.fst (Prod.mk.inj h).1⟩
          simp [h1, h2]
      · intro m2' _ hm2'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j' _ => by simp [hm2']
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun mx _ => Finset.sum_eq_zero fun j' _ => by simp [hw']
    · simp
  -- Now decompose both conditional MIs over W_i = wi and apply variational_f2J_le_GJFunc!
  have hmap2 : P_MYJ.map (fun t => (t.1, t.2.1 i, (suffixVec i t.2.1, prefixVec i t.2.2))) =
      Q2.map (fun t => (t.2.1, t.2.2, t.1)) := by
    refine probDist_eq_of_toVec ?_; funext ⟨m2, y2i, wi⟩
    rw [toVec, toVec, ← hQ2_pmf]
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single wi]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single m2]
      · rw [Finset.sum_eq_single y2i]; simp; intro y' _ hy'; simp [hy']; simp
      · intro m' _ hm'; refine Finset.sum_eq_zero fun y' _ => by simp [hm']
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun my _ => by simp [hw']
    · simp
  have hmapJ : P_MYJ.map (fun t => (t.1, t.2.2 i, (suffixVec i t.2.1, prefixVec i t.2.2))) =
      QJ.map (fun t => (t.2.1, t.2.2, t.1)) := by
    refine probDist_eq_of_toVec ?_; funext ⟨m2, ji, wi⟩
    rw [toVec, toVec, ← hQJ_pmf]
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single wi]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single m2]
      · rw [Finset.sum_eq_single ji]; simp; intro j' _ hj'; simp [hj']; simp
      · intro m' _ hm'; refine Finset.sum_eq_zero fun j' _ => by simp [hm']
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun mj _ => by simp [hw']
    · simp
  let eW := Fintype.equivFin Wtype
  let QW : ProbDist (Wtype × X) := Qi.map fun t => (t.1, t.2.2)
  have hQW_fst : QW.fst = Qi.fst := by rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [QW]; rw [map_comp_eq]; rfl
  have hQW_snd : QW.snd = PXi i := by
    rw [probDist_snd_eq_map]; dsimp only [QW, Qi, PXi]; rw [map_comp_eq, map_comp_eq]
    refine probDist_eq_of_toVec ?_; funext x
    simp only [toVec, ProbDist.map, Function.comp_def, Jext, extCodeJoint]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hx : t.2.1 i = x
    · simp only [hx, ↓reduceIte, ← Finset.mul_sum, ((chJ W WJ).power n).sum_one, mul_one]; rfl
    · simp only [hx, ↓reduceIte, Finset.sum_const_zero]
  let w : Fin (Fintype.card Wtype) → ℝ := fun l => QW.fst.pmf (eW.symm l)
  let q : Fin (Fintype.card Wtype) → ProbDist X := fun l =>
    if h : 0 < QW.fst.pmf (eW.symm l) then condDist QW (eW.symm l) h else PXi i
  refine ⟨Fintype.card Wtype, w, q, fun l => QW.fst.nonneg _, ?_, ?_, ?_⟩
  · rw [← QW.fst.sum_one]
    exact Finset.sum_nbij (fun l => eW.symm l) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => eW.symm.injective h) (fun wi _ => ⟨eW wi, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  · intro x; rw [← hQW_snd]; unfold ProbDist.snd
    refine Finset.sum_nbij (fun l => eW.symm l) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => eW.symm.injective h) (fun wi _ => ⟨eW wi, Finset.mem_univ _, by simp⟩) fun l _ => ?_
    by_cases hl : 0 < QW.fst.pmf (eW.symm l)
    · simp only [w, q, hl, ↓reduceDIte, condDist]; field_simp [ne_of_gt hl]
    · have hw0 : QW.fst.pmf (eW.symm l) = 0 := le_antisymm (not_lt.1 hl) (QW.fst.nonneg _)
      have hwx0 : QW.pmf (eW.symm l, x) = 0 := by
        have hle : QW.pmf (eW.symm l, x) ≤ QW.fst.pmf (eW.symm l) := by
          unfold ProbDist.fst; exact Finset.single_le_sum (fun x' _ => QW.nonneg _) (Finset.mem_univ x)
        linarith [QW.nonneg (eW.symm l, x)]
      simp [w, hw0, hwx0]
  · rw [hmap2, hmapJ, condMutualInfo_eq_sum_condDist Q2, condMutualInfo_eq_sum_condDist QJ, ← Finset.sum_sub_distrib]
    have hQ2_fst : Q2.fst = Qi.fst := by
      rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [Q2]; rw [map_comp_eq]
      refine probDist_eq_of_toVec ?_; funext wi
      simp only [toVec, ProbDist.map, Function.comp_def, DMC.joint, dmcPrecomp]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single wi]
      · simp only [↓reduceIte, ← Finset.mul_sum, (marginalSnd W).sum_one, mul_one]
        symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single wi]; · simp
        · intro w' _ hw'; refine Finset.sum_eq_zero fun mx _ => by simp [hw']
        · simp
      · intro w' _ hw'; refine Finset.sum_eq_zero fun mx _ => Finset.sum_eq_zero fun y _ => by simp [hw']
      · simp
    have hQJ_fst : QJ.fst = Qi.fst := by
      rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [QJ]; rw [map_comp_eq]
      refine probDist_eq_of_toVec ?_; funext wi
      simp only [toVec, ProbDist.map, Function.comp_def, DMC.joint, dmcPrecomp]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single wi]
      · simp only [↓reduceIte, ← Finset.mul_sum, (chJ W WJ).sum_one, mul_one]
        symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single wi]; · simp
        · intro w' _ hw'; refine Finset.sum_eq_zero fun mx _ => by simp [hw']
        · simp
      · intro w' _ hw'; refine Finset.sum_eq_zero fun mx _ => Finset.sum_eq_zero fun j _ => by simp [hw']
      · simp
    have hre : ∑ l : Fin (Fintype.card Wtype), w l * GJFunc W WJ (q l) =
        ∑ wi : Wtype, if h : 0 < Qi.fst.pmf wi then Qi.fst.pmf wi * GJFunc W WJ (condDist QW wi (hQW_fst.symm ▸ h)) else 0 := by
      refine Finset.sum_nbij (fun l => eW.symm l) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eW.symm.injective h) (fun wi _ => ⟨eW wi, Finset.mem_univ _, by simp⟩) fun l _ => ?_
      by_cases h : 0 < Qi.fst.pmf (eW.symm l)
      · have h' : 0 < QW.fst.pmf (eW.symm l) := hQW_fst.symm ▸ h
        simp [w, q, h, h', hQW_fst]
      · have h' : ¬ 0 < QW.fst.pmf (eW.symm l) := fun hh => h (hQW_fst ▸ hh)
        have hw0 : QW.fst.pmf (eW.symm l) = 0 := le_antisymm (not_lt.1 h') (QW.fst.nonneg _)
        simp [w, h, hw0]
    rw [hre]
    refine Finset.sum_le_sum fun wi _ => ?_
    by_cases hw : 0 < Qi.fst.pmf wi
    · have hw2 : 0 < Q2.fst.pmf wi := hQ2_fst ▸ hw
      have hwJ : 0 < QJ.fst.pmf wi := hQJ_fst ▸ hw
      simp only [hw, hw2, hwJ, ↓reduceDIte, hQ2_fst, hQJ_fst, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hw)
      have hQsnd : (condDist Qi wi hw).snd = condDist QW wi (hQW_fst.symm ▸ hw) := by
        refine probDist_eq_of_toVec ?_; funext x
        simp only [toVec, ProbDist.snd, condDist, hQW_fst]
        simp only [QW, ProbDist.map]
        rw [← Finset.sum_div]; congr 1
        rw [Fintype.sum_prod_type, Finset.sum_eq_single wi]
        · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun m2 _ => ?_
          rw [Finset.sum_eq_single x]; · simp
          · intro x' _ hx'; simp [hx']
          · simp
        · intro w' _ hw'; refine Finset.sum_eq_zero fun mx _ => by simp [hw']
        · simp
      rw [← hQsnd]
      have hc2 : condDist Q2 wi hw2 = ((dmcPrecomp (marginalSnd W) Prod.snd).joint (condDist Qi wi hw)).map
          fun z => (z.1.1, z.2) := by
        refine probDist_eq_of_toVec ?_; funext ⟨m2, y2i⟩
        simp only [toVec, condDist, hQ2_fst]
        simp only [Q2, ProbDist.map, DMC.joint, dmcPrecomp]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single wi]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single m2]
          · rw [Finset.sum_div, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m2]
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single y2i]; · simp [div_mul_eq_mul_div]
              · intro y' _ hy'; simp [hy']
              · simp
            · intro m' _ hm'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hm']
            · simp
          · intro m' _ hm'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hm']
          · simp
        · intro w' _ hw'; refine Finset.sum_eq_zero fun mx _ => Finset.sum_eq_zero fun y' _ => by simp [hw']
        · simp
      have hcJ : condDist QJ wi hwJ = ((dmcPrecomp (chJ W WJ) Prod.snd).joint (condDist Qi wi hw)).map
          fun z => (z.1.1, z.2) := by
        refine probDist_eq_of_toVec ?_; funext ⟨m2, ji⟩
        simp only [toVec, condDist, hQJ_fst]
        simp only [QJ, ProbDist.map, DMC.joint, dmcPrecomp]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single wi]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single m2]
          · rw [Finset.sum_div, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m2]
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single ji]; · simp [div_mul_eq_mul_div]
              · intro j' _ hj'; simp [hj']
              · simp
            · intro m' _ hm'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j' _ => by simp [hm']
            · simp
          · intro m' _ hm'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j' _ => by simp [hm']
          · simp
        · intro w' _ hw'; refine Finset.sum_eq_zero fun mx _ => Finset.sum_eq_zero fun j' _ => by simp [hw']
        · simp
      rw [hc2, hcJ]
      exact variational_f2J_le_GJFunc W WJ (condDist Qi wi hw)
    · have hw2 : ¬ 0 < Q2.fst.pmf wi := fun h => hw (hQ2_fst ▸ h)
      have hwJ : ¬ 0 < QJ.fst.pmf wi := fun h => hw (hQJ_fst ▸ h)
      simp [hw, hw2, hwJ]

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
