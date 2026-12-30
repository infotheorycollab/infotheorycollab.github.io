import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2b

/-! # Finite entropy and block-history reductions for partial degradation -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

lemma dot_kSourceTuple_four {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)] (R : ProbDist (X × (∀ j : Fin 3, Y j)))
    (n K : ℕ) (f : (Fin n → X) → Fin K) (w : Fin 4 → ℝ) :
    let Rn := prodDist R n
    let F := fun (z : Fin n → X × (∀ j : Fin 3, Y j)) => f (fun i => (z i).1)
    dot w (kSourceTuple R n K f) =
      (w 0 * condEntropy (Rn.map (fun z => (fun i => (z i).1, F z))) +
       w 1 * condEntropy (Rn.map (fun z => (fun i => (z i).2 0, F z))) +
       w 2 * condEntropy (Rn.map (fun z => (fun i => (z i).2 1, F z))) +
       w 3 * condEntropy (Rn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
  intro Rn F
  rw [dot, Fin.sum_univ_four]
  change w 0 * (condEntropy (Rn.map (fun z => (fun i => (z i).1, F z))) / n) +
    w 1 * (condEntropy (Rn.map (fun z => (fun i => (z i).2 0, F z))) / n) +
    w 2 * (condEntropy (Rn.map (fun z => (fun i => (z i).2 1, F z))) / n) +
    w 3 * (condEntropy (Rn.map (fun z => (fun i => (z i).2 2, F z))) / n) = _
  ring

/-! ### 1. Physical Coupling for `X - Y₂ - Y₃` (`Y₁ ⊥ (Y₂, Y₃) | X`) -/

/-- Physical coupling `P_deg` with `Y₁ ⊥ (Y₂, Y₃) | X` and `X - Y₂ - Y₃` via `D23`. -/
def partiallyDegradedCoupling {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (D23 : Channel (Y 1) (Y 2)) :
    ProbDist (X × (∀ j : Fin 3, Y j)) where
  pmf := fun t =>
    P.fst.pmf t.1 * (sourceChannel P 0 t.1).pmf (t.2 0) *
      (sourceChannel P 1 t.1).pmf (t.2 1) * (D23 (t.2 1)).pmf (t.2 2)
  nonneg := fun t =>
    mul_nonneg (mul_nonneg (mul_nonneg (P.fst.nonneg t.1) ((sourceChannel P 0 t.1).nonneg _))
      ((sourceChannel P 1 t.1).nonneg _)) ((D23 _).nonneg _)
  sum_one := by
    let e3 : (∀ j : Fin 3, Y j) ≃ (Y 0 × Y 1 × Y 2) :=
      { toFun := fun y => (y 0, y 1, y 2)
        invFun := fun p j => match j with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
        left_inv := fun y => funext fun j => by fin_cases j <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : X,
        ∑ y : (∀ j : Fin 3, Y j),
          P.fst.pmf x * (sourceChannel P 0 x).pmf (y 0) *
            (sourceChannel P 1 x).pmf (y 1) * (D23 (y 1)).pmf (y 2) = P.fst.pmf x := fun x => by
      refine (Fintype.sum_equiv e3 _ (fun p =>
        P.fst.pmf x * (sourceChannel P 0 x).pmf p.1 * (sourceChannel P 1 x).pmf p.2.1 * (D23 p.2.1).pmf p.2.2)
        (fun _ => rfl)).trans ?_
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (D23 _).sum_one, mul_one]
      simp_rw [← Finset.mul_sum, (sourceChannel P 1 x).sum_one, mul_one]
      rw [← Finset.mul_sum, (sourceChannel P 0 x).sum_one, mul_one]
    simp_rw [hinner]; exact P.fst.sum_one

lemma partiallyDegradedCoupling_fst {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (D23 : Channel (Y 1) (Y 2)) :
    (partiallyDegradedCoupling P D23).fst = P.fst := by
  let e3 : (∀ j : Fin 3, Y j) ≃ (Y 0 × Y 1 × Y 2) :=
    { toFun := fun y => (y 0, y 1, y 2)
      invFun := fun p j => match j with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun y => funext fun j => by fin_cases j <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  apply ProbDist.ext_pmf; funext x
  change ∑ y : (∀ j : Fin 3, Y j),
    P.fst.pmf x * (sourceChannel P 0 x).pmf (y 0) *
      (sourceChannel P 1 x).pmf (y 1) * (D23 (y 1)).pmf (y 2) = P.fst.pmf x
  refine (Fintype.sum_equiv e3 _ (fun p =>
    P.fst.pmf x * (sourceChannel P 0 x).pmf p.1 * (sourceChannel P 1 x).pmf p.2.1 * (D23 p.2.1).pmf p.2.2)
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (D23 _).sum_one, mul_one]
  simp_rw [← Finset.mul_sum, (sourceChannel P 1 x).sum_one, mul_one]
  rw [← Finset.mul_sum, (sourceChannel P 0 x).sum_one, mul_one]

lemma partiallyDegradedCoupling_marg {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (D23 : Channel (Y 1) (Y 2))
    (hdeg : sourceChannel P 2 = compChannel (sourceChannel P 1) D23) (j : Fin 3) :
    (partiallyDegradedCoupling P D23).map (fun t => (t.1, t.2 j)) = P.map (fun t => (t.1, t.2 j)) := by
  classical
  let e3 : (∀ l : Fin 3, Y l) ≃ (Y 0 × Y 1 × Y 2) :=
    { toFun := fun y => (y 0, y 1, y 2)
      invFun := fun p l => match l with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun y => funext fun l => by fin_cases l <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  apply ProbDist.ext_pmf; funext ⟨x, yj⟩
  have hsc := (congrArg (fun d => d.pmf (x, yj)) (sourceChannel_joint P j)).symm
  dsimp only [jointOfChannel] at hsc; rw [← hsc]
  dsimp only [ProbDist.map, partiallyDegradedCoupling]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · fin_cases j
    · refine (Fintype.sum_equiv e3
        (fun y => @ite ℝ ((x, y 0) = (x, yj)) (Classical.propDecidable _)
          (P.fst.pmf x * (sourceChannel P 0 x).pmf (y 0) * (sourceChannel P 1 x).pmf (y 1) *
            (D23 (y 1)).pmf (y 2)) 0)
        (fun p =>
        if (x, p.1) = (x, yj) then P.fst.pmf x * (sourceChannel P 0 x).pmf p.1 * (sourceChannel P 1 x).pmf p.2.1 * (D23 p.2.1).pmf p.2.2 else 0) (fun y => by dsimp only [e3, Equiv.coe_fn_mk]; split_ifs <;> rfl)).trans ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (ι := Y 0) yj]
      · simp only [↓reduceIte, Fintype.sum_prod_type, ← Finset.mul_sum, (D23 _).sum_one, mul_one, (sourceChannel P 1 x).sum_one]
        rfl
      · intro y0' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine (Fintype.sum_equiv e3
        (fun y => @ite ℝ ((x, y 1) = (x, yj)) (Classical.propDecidable _)
          (P.fst.pmf x * (sourceChannel P 0 x).pmf (y 0) * (sourceChannel P 1 x).pmf (y 1) *
            (D23 (y 1)).pmf (y 2)) 0)
        (fun p =>
        if (x, p.2.1) = (x, yj) then P.fst.pmf x * (sourceChannel P 0 x).pmf p.1 * (sourceChannel P 1 x).pmf p.2.1 * (D23 p.2.1).pmf p.2.2 else 0) (fun y => by dsimp only [e3, Equiv.coe_fn_mk]; split_ifs <;> rfl)).trans ?_
      rw [Fintype.sum_prod_type]
      have h1 : ∀ y0 : Y 0, ∑ p : Y 1 × Y 2,
          (if (x, p.1) = (x, yj) then P.fst.pmf x * (sourceChannel P 0 x).pmf y0 * (sourceChannel P 1 x).pmf p.1 * (D23 p.1).pmf p.2 else 0) =
          P.fst.pmf x * (sourceChannel P 0 x).pmf y0 * (sourceChannel P 1 x).pmf yj := fun y0 => by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (ι := Y 1) yj]
        · simp only [↓reduceIte, ← Finset.mul_sum, (D23 yj).sum_one, mul_one]
        · intro y1' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      have hpull : ∑ y0 : Y 0, P.fst.pmf x * (sourceChannel P 0 x).pmf y0 * (sourceChannel P 1 x).pmf yj =
          (∑ y0 : Y 0, (sourceChannel P 0 x).pmf y0) * (P.fst.pmf x * (sourceChannel P 1 x).pmf yj) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull, (sourceChannel P 0 x).sum_one, one_mul]
      rfl
    · refine (Fintype.sum_equiv e3
        (fun y => @ite ℝ ((x, y 2) = (x, yj)) (Classical.propDecidable _)
          (P.fst.pmf x * (sourceChannel P 0 x).pmf (y 0) * (sourceChannel P 1 x).pmf (y 1) *
            (D23 (y 1)).pmf (y 2)) 0)
        (fun p =>
        if (x, p.2.2) = (x, yj) then P.fst.pmf x * (sourceChannel P 0 x).pmf p.1 * (sourceChannel P 1 x).pmf p.2.1 * (D23 p.2.1).pmf p.2.2 else 0) (fun y => by dsimp only [e3, Equiv.coe_fn_mk]; split_ifs <;> rfl)).trans ?_
      rw [Fintype.sum_prod_type]
      have h1 : ∀ y0 : Y 0, ∑ p : Y 1 × Y 2,
          (if (x, p.2) = (x, yj) then P.fst.pmf x * (sourceChannel P 0 x).pmf y0 * (sourceChannel P 1 x).pmf p.1 * (D23 p.1).pmf p.2 else 0) =
          (sourceChannel P 0 x).pmf y0 * (P.fst.pmf x * (compChannel (sourceChannel P 1) D23 x).pmf yj) := fun y0 => by
        rw [Fintype.sum_prod_type]
        have h2 : ∀ y1 : Y 1, ∑ y2 : Y 2,
            (if (x, y2) = (x, yj) then P.fst.pmf x * (sourceChannel P 0 x).pmf y0 * (sourceChannel P 1 x).pmf y1 * (D23 y1).pmf y2 else 0) =
            (sourceChannel P 0 x).pmf y0 * (P.fst.pmf x * ((sourceChannel P 1 x).pmf y1 * (D23 y1).pmf yj)) := fun y1 => by
          rw [Finset.sum_eq_single (ι := Y 2) yj]
          · simp only [↓reduceIte]; ring
          · intro y2' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h2, ← Finset.mul_sum]; rfl
      simp_rw [h1, ← Finset.sum_mul, (sourceChannel P 0 x).sum_one, one_mul]
      change _ = P.fst.pmf x * (sourceChannel P 2 x).pmf yj
      rw [hdeg]
  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma kSourceSupport_partiallyDegradedCoupling {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (D23 : Channel (Y 1) (Y 2))
    (hdeg : sourceChannel P 2 = compChannel (sourceChannel P 1) D23) (w : Fin 4 → ℝ) :
    kSourceSupport (partiallyDegradedCoupling P D23) w = kSourceSupport P w := by
  unfold kSourceSupport
  rw [kSourceRegion_eq_of_marginals _ P (partiallyDegradedCoupling_fst P D23)
    (partiallyDegradedCoupling_marg P D23 hdeg)]

/-! ### 2. Kernel Factorization Lemmas under `prodDist (partiallyDegradedCoupling P D23) n` -/

/-- Summing out the unselected coordinates of independent draws. -/
private theorem productPmf_restrict_sum {I J T : Type} [Fintype I] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J]
    (f : J ↪ I) (W : I → ProbDist T) (v : J → T) : (by
      classical
      exact (∑ y : I → T, if (fun j => y (f j)) = v then ∏ i : I, (W i).pmf (y i) else 0) =
        ∏ j : J, (W (f j)).pmf (v j)) := by
  classical
  let L : I → T → ℝ := fun i t =>
    if h : ∃ j, f j = i then
      if t = v (Classical.choose h) then (W i).pmf t else 0
    else (W i).pmf t
  have hL (j : J) (t : T) :
      L (f j) t = if t = v j then (W (f j)).pmf t else 0 := by
    have hj : ∃ k, f k = f j := ⟨j, rfl⟩
    have heq : Classical.choose hj = j := f.injective (Classical.choose_spec hj)
    simp only [L, dif_pos hj, heq]
  have hTerm (y : I → T) :
      (if (fun j => y (f j)) = v then ∏ i : I, (W i).pmf (y i) else 0) =
        ∏ i : I, L i (y i) := by
    by_cases h : (fun j => y (f j)) = v
    · rw [if_pos h]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : ∃ j, f j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hL, if_pos (congrFun h j)]
      · simp only [L, dif_neg hi]
    · rw [if_neg h]
      obtain ⟨j, hj⟩ : ∃ j, y (f j) ≠ v j := by
        by_contra! hn
        exact h (funext hn)
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (f j)) ?_
      rw [hL, if_neg hj]
  simp_rw [hTerm]
  rw [← Fintype.prod_sum (fun i t => L i t)]
  have hMarg (j : J) : ∑ t : T, L (f j) t = (W (f j)).pmf (v j) := by
    simp_rw [hL]
    simp
  let S : Finset I := Finset.univ.image f
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · dsimp only [S]
    rw [Finset.prod_image (fun j _ k _ h => f.injective h)]
    exact Finset.prod_congr rfl fun j _ => hMarg j
  · intro i _ hi
    have hn : ¬ ∃ j, f j = i := fun h => hi (by simpa [S] using h)
    simp only [L, dif_neg hn, ProbDist.sum_one]

/-- Conditional entropy is unchanged by sampling independent channel outputs from a known input. -/
lemma condEntropy_eq_of_product_kernel {Ω V I J T A C : Type}
    [Fintype Ω] [Fintype V] [Fintype I] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J] [Fintype A] [Fintype C]
    (P : ProbDist Ω) (e : Ω ≃ V × (I → T))
    (base : V → ℝ) (W : V → I → ProbDist T) (f : J ↪ I)
    (a : V → A) (c : V → C) (κ : C → J → ProbDist T)
    (hpmf : ∀ (u : V) (y : I → T), P.pmf (e.symm (u, y)) =
      base u * ∏ i : I, (W u i).pmf (y i))
    (hW : ∀ u j, W u (f j) = κ (c u) j) :
    condEntropy (P.map (fun z => (a (e z).1, ((fun j => (e z).2 (f j)), c (e z).1)))) =
      condEntropy (P.map (fun z => (a (e z).1, c (e z).1))) := by
  classical
  let Q := P.map (fun z => (a (e z).1, (fun j => (e z).2 (f j)), c (e z).1))
  let Ker : C → ProbDist (J → T) := fun c0 =>
    { pmf := fun y => ∏ j : J, (κ c0 j).pmf (y j)
      nonneg := fun y => Finset.prod_nonneg fun j _ => (κ c0 j).nonneg _
      sum_one := by
        rw [← Fintype.prod_sum (fun j t => (κ c0 j).pmf t)]
        simp only [ProbDist.sum_one, Finset.prod_const_one] }
  have hQ : ∀ a0 y0 c0, Q.pmf (a0, y0, c0) =
      (Q.map (fun t => (t.1, t.2.2))).pmf (a0, c0) * (Ker c0).pmf y0 := by
    intro a0 y0 c0
    have hL :
        Q.pmf (a0, y0, c0) =
          (∑ u, if (a u, c u) = (a0, c0) then base u else 0) * (Ker c0).pmf y0 := by
      dsimp only [Q, ProbDist.map]
      refine (Fintype.sum_equiv e
        (fun z => @ite ℝ ((a (e z).1, (fun j => (e z).2 (f j)), c (e z).1) = (a0, y0, c0))
          (Classical.propDecidable _) (P.pmf z) 0)
        (fun t => if (a t.1, (fun j => t.2 (f j)), c t.1) = (a0, y0, c0) then P.pmf (e.symm t) else 0)
        (fun z => by rw [e.symm_apply_apply]; split_ifs <;> rfl)).trans ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : (a u, c u) = (a0, c0)
      · have ha : a u = a0 := (Prod.mk.inj hu).1
        have hc : c u = c0 := (Prod.mk.inj hu).2
        simp only [if_pos hu, Prod.mk.injEq, ha, hc, true_and, and_true, hpmf]
        calc
          _ = base u * ∑ y : I → T, if (fun j => y (f j)) = y0 then ∏ i : I, (W u i).pmf (y i) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : (fun j => y (f j)) = y0 <;> simp [hy]
          _ = _ := by
            rw [productPmf_restrict_sum f (W u) y0]
            simp only [Ker, hW, hc, ↓reduceIte]
      · rw [if_neg hu, zero_mul]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [if_neg]
        intro hy
        exact hu (Prod.ext (Prod.mk.inj hy).1 (Prod.mk.inj (Prod.mk.inj hy).2).2)
    have hR : (Q.map (fun t => (t.1, t.2.2))).pmf (a0, c0) =
        ∑ u, if (a u, c u) = (a0, c0) then base u else 0 := by
      dsimp only [Q]
      rw [InfoTheory.Bridge.map_comp_eq]
      dsimp only [ProbDist.map]
      refine (Fintype.sum_equiv e
        (fun z => @ite ℝ ((a (e z).1, c (e z).1) = (a0, c0)) (Classical.propDecidable _) (P.pmf z) 0)
        (fun t => if (a t.1, c t.1) = (a0, c0) then P.pmf (e.symm t) else 0)
        (fun z => by rw [e.symm_apply_apply]; split_ifs <;> rfl)).trans ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : (a u, c u) = (a0, c0)
      · simp only [if_pos hu, hpmf]
        rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i t => (W u i).pmf t)]
        simp only [ProbDist.sum_one, Finset.prod_const_one, mul_one]
      · simp [hu]
    rw [hL, hR]
  have h := condEntropy_eq_of_kernel_factor Q Ker hQ
  dsimp only [Q] at h
  rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h
  exact h
private def degradedBlockSplitLast {n : ℕ} {X : Type} {Y : Fin 3 → Type} :
    (Fin n → X × (∀ j : Fin 3, Y j)) ≃ ((Fin n → X × Y 0 × Y 1) × (Fin n → Y 2)) :=
  { toFun := fun z => (fun r => ((z r).1, (z r).2 0, (z r).2 1), fun r => (z r).2 2)
    invFun := fun p r => ((p.1 r).1, fun l =>
      match l with | 0 => (p.1 r).2.1 | 1 => (p.1 r).2.2 | 2 => p.2 r)
    left_inv := fun z => funext fun r => Prod.ext rfl (funext fun l => by fin_cases l <;> rfl)
    right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun r => rfl) (funext fun r => rfl) }

private def degradedBlockTailIndices {n : ℕ} (i : Fin n) : Fin (n - 1 - i.1) ↪ Fin n :=
  ⟨fun r => ⟨i.1 + 1 + r.1, by have := r.2; have := i.2; omega⟩,
    fun r t h => by
      have hi := congrArg (fun j : Fin n => j.1) h
      apply Fin.ext
      dsimp only at hi
      omega⟩

private theorem degradedBlockSplitLast_pmf {n : ℕ} {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)] (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D23 : Channel (Y 1) (Y 2)) (u : Fin n → X × Y 0 × Y 1) (y : Fin n → Y 2) :
    (prodDist (partiallyDegradedCoupling P D23) n).pmf
      ((degradedBlockSplitLast (X := X) (Y := Y)).symm (u, y)) =
      (∏ r : Fin n, P.fst.pmf (u r).1 * (sourceChannel P 0 (u r).1).pmf (u r).2.1 *
        (sourceChannel P 1 (u r).1).pmf (u r).2.2) *
        ∏ r : Fin n, (D23 (u r).2.2).pmf (y r) := by
  rw [← Finset.prod_mul_distrib]
  rfl

private def degradedFirstOrSecond {X : Type} {Y : Fin 3 → Type}
    (j : Fin 3) (hj : j ≠ 2) (t : X × Y 0 × Y 1) : Y j :=
  match j, hj with
  | 0, _ => t.2.1
  | 1, _ => t.2.2
  | 2, h => (h rfl).elim

private theorem degradedBlockSplitLast_firstOrSecond {n : ℕ} {X : Type} {Y : Fin 3 → Type}
    (i : Fin n) (j : Fin 3) (hj : j ≠ 2) (z : Fin n → X × (∀ k : Fin 3, Y k)) :
    degradedFirstOrSecond j hj ((degradedBlockSplitLast z).1 i) = (z i).2 j := by
  fin_cases j
  · rfl
  · rfl
  · exact (hj rfl).elim

/-- Under `Pn = prodDist (partiallyDegradedCoupling P D23) n`, for any `jA ∈ {0, 1}`,
    `H(Y_{jA, i} | F, Y_{1,<i}, Y_{2,>i}, Y_{3,>i}) = H(Y_{jA, i} | F, Y_{1,<i}, Y_{2,>i})`
    because `Y_{3,>i}` is generated memorylessly from `Y_{2,>i}` via `D23`. -/
lemma prodDist_deg_drop_Y3_suffix {n K : ℕ} {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (D23 : Channel (Y 1) (Y 2))
    (f : (Fin n → X) → Fin K) (i : Fin n) (jA : Fin 3) (hjA : jA ≠ 2) :
    let Pn := prodDist (partiallyDegradedCoupling P D23) n
    let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun r => (z r).1)
    condEntropy (Pn.map (fun z => ((z i).2 jA,
      (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0),
       InfoTheory.Bridge.suffixVec i (fun r => (z r).2 1),
       InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2))))) =
    condEntropy (Pn.map (fun z => ((z i).2 jA,
      (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0),
       InfoTheory.Bridge.suffixVec i (fun r => (z r).2 1))))) := by
  classical
  intro Pn F
  let e := degradedBlockSplitLast (n := n) (X := X) (Y := Y)
  let base : (Fin n → X × Y 0 × Y 1) → ℝ := fun u =>
    ∏ r : Fin n, P.fst.pmf (u r).1 * (sourceChannel P 0 (u r).1).pmf (u r).2.1 *
      (sourceChannel P 1 (u r).1).pmf (u r).2.2
  let obs : (Fin n → X × Y 0 × Y 1) → Fin n → Y 1 := fun u r => (u r).2.2
  let a := fun (u : Fin n → X × Y 0 × Y 1) => degradedFirstOrSecond jA hjA (u i)
  let c := fun (u : Fin n → X × Y 0 × Y 1) =>
    (f (fun r => (u r).1), InfoTheory.Bridge.prefixVec i (fun r => (u r).2.1),
      InfoTheory.Bridge.suffixVec i (obs u))
  have h := condEntropy_eq_of_product_kernel Pn e base (fun u r => D23 (obs u r))
    (degradedBlockTailIndices i) a c (fun t r => D23 (t.2.2 r))
    (degradedBlockSplitLast_pmf P D23) (fun _ _ => rfl)
  have ha (z : Fin n → X × (∀ j : Fin 3, Y j)) : a (e z).1 = (z i).2 jA :=
    degradedBlockSplitLast_firstOrSecond i jA hjA z
  simp_rw [ha] at h
  let eOrd : ((Fin (n - 1 - i.1) → Y 2) × (Fin K × (Fin i.1 → Y 0) × (Fin (n - 1 - i.1) → Y 1))) ≃
      (Fin K × (Fin i.1 → Y 0) × (Fin (n - 1 - i.1) → Y 1) × (Fin (n - 1 - i.1) → Y 2)) :=
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
      invFun := fun q => (q.2.2.2, (q.1, q.2.1, q.2.2.1))
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hOrd := condEntropy_map_prodCongr
    (Pn.map (fun z => ((z i).2 jA, (InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2), c (e z).1))))
    (Equiv.refl _) eOrd
  rw [InfoTheory.Bridge.map_comp_eq] at hOrd
  exact hOrd.trans h

/-- Under `Pn = prodDist (partiallyDegradedCoupling P D23) n`, for `jB ∈ {1, 2}`,
    `Y_{1,<i}` is conditionally independent of `X_i` given `(X_{<i}, Y_{jB}^n, F)`. -/
lemma prodDist_deg_Y1_prefix_indep {n K : ℕ} {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (D23 : Channel (Y 1) (Y 2))
    (f : (Fin n → X) → Fin K) (i : Fin n) (jB : Fin 3) (hjB : jB ≠ 0) :
    let Pn := prodDist (partiallyDegradedCoupling P D23) n
    let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun r => (z r).1)
    condEntropy (Pn.map (fun z => ((z i).1, (InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0),
      (InfoTheory.Bridge.prefixVec i (fun r => (z r).1), (fun r => (z r).2 jB, F z)))))) =
    condEntropy (Pn.map (fun z => ((z i).1,
      (InfoTheory.Bridge.prefixVec i (fun r => (z r).1), (fun r => (z r).2 jB, F z))))) := by
  classical
  intro Pn F
  let e : (Fin n → X × (∀ l : Fin 3, Y l)) ≃ ((Fin n → X × Y 1 × Y 2) × (Fin n → Y 0)) :=
    { toFun := fun z => (fun r => ((z r).1, (z r).2 1, (z r).2 2), fun r => (z r).2 0)
      invFun := fun p r => ((p.1 r).1, fun l =>
        match l with | 0 => p.2 r | 1 => (p.1 r).2.1 | 2 => (p.1 r).2.2)
      left_inv := fun z => funext fun r => Prod.ext rfl (funext fun l => by fin_cases l <;> rfl)
      right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun _ => rfl) (funext fun _ => rfl) }
  let projB : (Fin n → X × Y 1 × Y 2) → (Fin n → Y jB) := fun u r =>
    match jB, hjB with
    | 0, h => (h rfl).elim
    | 1, _ => (u r).2.1
    | 2, _ => (u r).2.2
  have hB (z : Fin n → X × (∀ l : Fin 3, Y l)) :
      projB (e z).1 = (fun r => (z r).2 jB) := by
    fin_cases jB
    · exact (hjB rfl).elim
    · rfl
    · rfl
  let base : (Fin n → X × Y 1 × Y 2) → ℝ := fun u =>
    ∏ r : Fin n, P.fst.pmf (u r).1 * (sourceChannel P 1 (u r).1).pmf (u r).2.1 *
      (D23 (u r).2.1).pmf (u r).2.2
  let W : (Fin n → X × Y 1 × Y 2) → Fin n → ProbDist (Y 0) :=
    fun u r => sourceChannel P 0 (u r).1
  have hpmf (u : Fin n → X × Y 1 × Y 2) (y : Fin n → Y 0) :
      Pn.pmf (e.symm (u, y)) = base u * ∏ r : Fin n, (W u r).pmf (y r) := by
    dsimp only [Pn, prodDist]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    change P.fst.pmf (u r).1 * (sourceChannel P 0 (u r).1).pmf (y r) *
        (sourceChannel P 1 (u r).1).pmf (u r).2.1 * (D23 (u r).2.1).pmf (u r).2.2 =
      P.fst.pmf (u r).1 * (sourceChannel P 1 (u r).1).pmf (u r).2.1 *
        (D23 (u r).2.1).pmf (u r).2.2 * (sourceChannel P 0 (u r).1).pmf (y r)
    ring
  let c := fun (u : Fin n → X × Y 1 × Y 2) =>
    (InfoTheory.Bridge.prefixVec i (fun r => (u r).1), (projB u, f (fun r => (u r).1)))
  have h := condEntropy_eq_of_product_kernel Pn e base W (Fin.castLEEmb (Nat.le_of_lt i.2))
    (fun u => (u i).1) c (fun t r => sourceChannel P 0 (t.1 r)) hpmf (fun _ _ => rfl)
  dsimp only [c] at h
  simp_rw [hB] at h
  exact h

/-- Under `Pn = prodDist (partiallyDegradedCoupling P D23) n`,
    `(Y_{1,<i}, Y_{3,>i})` is conditionally independent of `X_i` given `(X_{<i}, Y_2^n, F)`. -/
lemma prodDist_deg_Y1pref_Y3suff_indep {n K : ℕ} {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (D23 : Channel (Y 1) (Y 2))
    (f : (Fin n → X) → Fin K) (i : Fin n) :
    let Pn := prodDist (partiallyDegradedCoupling P D23) n
    let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun r => (z r).1)
    condEntropy (Pn.map (fun z => ((z i).1,
      ((InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2)),
       (InfoTheory.Bridge.prefixVec i (fun r => (z r).1), (fun r => (z r).2 1, F z)))))) =
    condEntropy (Pn.map (fun z => ((z i).1,
      (InfoTheory.Bridge.prefixVec i (fun r => (z r).1), (fun r => (z r).2 1, F z))))) := by
  classical
  intro Pn F
  let e := degradedBlockSplitLast (n := n) (X := X) (Y := Y)
  let base : (Fin n → X × Y 0 × Y 1) → ℝ := fun u =>
    ∏ r : Fin n, P.fst.pmf (u r).1 * (sourceChannel P 0 (u r).1).pmf (u r).2.1 *
      (sourceChannel P 1 (u r).1).pmf (u r).2.2
  let obs : (Fin n → X × Y 0 × Y 1) → Fin n → Y 1 := fun u r => (u r).2.2
  rw [← prodDist_deg_Y1_prefix_indep P D23 f i 1 (by decide)]
  let c := fun (u : Fin n → X × Y 0 × Y 1) =>
    (InfoTheory.Bridge.prefixVec i (fun r => (u r).2.1),
      (InfoTheory.Bridge.prefixVec i (fun r => (u r).1), (obs u, f (fun r => (u r).1))))
  have h := condEntropy_eq_of_product_kernel Pn e base (fun u r => D23 (obs u r))
    (degradedBlockTailIndices i) (fun u => (u i).1) c (fun t r => D23 (t.2.2.1 (degradedBlockTailIndices i r)))
    (degradedBlockSplitLast_pmf P D23) (fun _ _ => rfl)
  let eOrd : ((Fin (n - 1 - i.1) → Y 2) × ((Fin i.1 → Y 0) × ((Fin i.1 → X) × ((Fin n → Y 1) × Fin K)))) ≃
      (((Fin i.1 → Y 0) × (Fin (n - 1 - i.1) → Y 2)) × ((Fin i.1 → X) × ((Fin n → Y 1) × Fin K))) :=
    { toFun := fun t => ((t.2.1, t.1), t.2.2)
      invFun := fun t => (t.1.2, (t.1.1, t.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hOrd := condEntropy_map_prodCongr
    (Pn.map (fun z => ((z i).1, (InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2), c (e z).1))))
    (Equiv.refl _) eOrd
  rw [InfoTheory.Bridge.map_comp_eq] at hOrd
  exact hOrd.trans h

/-- Under `Pn = prodDist (partiallyDegradedCoupling P D23) n`, for `jA ∈ {0, 1}`,
    `H(Y_{jA, i} | F, Y_{2,<i}, Y_{3,<i}, Y_{1,>i}) = H(Y_{jA, i} | F, Y_{2,<i}, Y_{1,>i})`
    because `Y_{3,<i}` is generated memorylessly from `Y_{2,<i}` via `D23`. -/
lemma prodDist_deg_drop_Y3_prefix {n K : ℕ} {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (D23 : Channel (Y 1) (Y 2))
    (f : (Fin n → X) → Fin K) (i : Fin n) (jA : Fin 3) (hjA : jA ≠ 2) :
    let Pn := prodDist (partiallyDegradedCoupling P D23) n
    let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun r => (z r).1)
    condEntropy (Pn.map (fun z => ((z i).2 jA,
      (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 1),
       InfoTheory.Bridge.prefixVec i (fun r => (z r).2 2),
       InfoTheory.Bridge.suffixVec i (fun r => (z r).2 0))))) =
    condEntropy (Pn.map (fun z => ((z i).2 jA,
      (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 1),
       InfoTheory.Bridge.suffixVec i (fun r => (z r).2 0))))) := by
  classical
  intro Pn F
  let e := degradedBlockSplitLast (n := n) (X := X) (Y := Y)
  let base : (Fin n → X × Y 0 × Y 1) → ℝ := fun u =>
    ∏ r : Fin n, P.fst.pmf (u r).1 * (sourceChannel P 0 (u r).1).pmf (u r).2.1 *
      (sourceChannel P 1 (u r).1).pmf (u r).2.2
  let obs : (Fin n → X × Y 0 × Y 1) → Fin n → Y 1 := fun u r => (u r).2.2
  let a := fun (u : Fin n → X × Y 0 × Y 1) => degradedFirstOrSecond jA hjA (u i)
  let c := fun (u : Fin n → X × Y 0 × Y 1) =>
    (f (fun r => (u r).1), InfoTheory.Bridge.prefixVec i (obs u),
      InfoTheory.Bridge.suffixVec i (fun r => (u r).2.1))
  have h := condEntropy_eq_of_product_kernel Pn e base (fun u r => D23 (obs u r))
    (Fin.castLEEmb (Nat.le_of_lt i.2)) a c (fun t r => D23 (t.2.1 r))
    (degradedBlockSplitLast_pmf P D23) (fun _ _ => rfl)
  have ha (z : Fin n → X × (∀ j : Fin 3, Y j)) : a (e z).1 = (z i).2 jA :=
    degradedBlockSplitLast_firstOrSecond i jA hjA z
  simp_rw [ha] at h
  let eOrd : ((Fin i.1 → Y 2) × (Fin K × (Fin i.1 → Y 1) × (Fin (n - 1 - i.1) → Y 0))) ≃
      (Fin K × (Fin i.1 → Y 1) × (Fin i.1 → Y 2) × (Fin (n - 1 - i.1) → Y 0)) :=
    { toFun := fun t => (t.2.1, t.2.2.1, t.1, t.2.2.2)
      invFun := fun t => (t.2.2.1, (t.1, t.2.1, t.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hOrd := condEntropy_map_prodCongr
    (Pn.map (fun z => ((z i).2 jA, (InfoTheory.Bridge.prefixVec i (fun r => (z r).2 2), c (e z).1))))
    (Equiv.refl _) eOrd
  rw [InfoTheory.Bridge.map_comp_eq] at hOrd
  exact hOrd.trans h

/-- Under `Pn = prodDist (partiallyDegradedCoupling P D23) n`,
    `(Y_{2,<i}, Y_{3,<i})` is conditionally independent of `X_i` given `(X_{<i}, Y_1^n, F)`. -/
lemma prodDist_deg_Y23_prefix_indep {n K : ℕ} {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (D23 : Channel (Y 1) (Y 2))
    (f : (Fin n → X) → Fin K) (i : Fin n) :
    let Pn := prodDist (partiallyDegradedCoupling P D23) n
    let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun r => (z r).1)
    condEntropy (Pn.map (fun z => ((z i).1,
      ((InfoTheory.Bridge.prefixVec i (fun r => (z r).2 1), InfoTheory.Bridge.prefixVec i (fun r => (z r).2 2)),
       (InfoTheory.Bridge.prefixVec i (fun r => (z r).1), (fun r => (z r).2 0, F z)))))) =
    condEntropy (Pn.map (fun z => ((z i).1,
      (InfoTheory.Bridge.prefixVec i (fun r => (z r).1), (fun r => (z r).2 0, F z))))) := by
  classical
  intro Pn F
  let e : (Fin n → X × (∀ l : Fin 3, Y l)) ≃ ((Fin n → X × Y 0) × (Fin n → Y 1 × Y 2)) :=
    { toFun := fun z => (fun r => ((z r).1, (z r).2 0), fun r => ((z r).2 1, (z r).2 2))
      invFun := fun p r => ((p.1 r).1, fun l =>
        match l with | 0 => (p.1 r).2 | 1 => (p.2 r).1 | 2 => (p.2 r).2)
      left_inv := fun z => funext fun r => Prod.ext rfl (funext fun l => by fin_cases l <;> rfl)
      right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun _ => rfl) (funext fun _ => rfl) }
  let base : (Fin n → X × Y 0) → ℝ := fun u =>
    ∏ r : Fin n, P.fst.pmf (u r).1 * (sourceChannel P 0 (u r).1).pmf (u r).2
  let W : X → ProbDist (Y 1 × Y 2) := fun x => jointOfChannel (sourceChannel P 1 x) D23
  have hpmf (u : Fin n → X × Y 0) (y : Fin n → Y 1 × Y 2) :
      Pn.pmf (e.symm (u, y)) = base u * ∏ r : Fin n, (W (u r).1).pmf (y r) := by
    dsimp only [Pn, prodDist]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    change P.fst.pmf (u r).1 * (sourceChannel P 0 (u r).1).pmf (u r).2 *
        (sourceChannel P 1 (u r).1).pmf (y r).1 * (D23 (y r).1).pmf (y r).2 =
      P.fst.pmf (u r).1 * (sourceChannel P 0 (u r).1).pmf (u r).2 *
        ((sourceChannel P 1 (u r).1).pmf (y r).1 * (D23 (y r).1).pmf (y r).2)
    ring
  let c := fun (u : Fin n → X × Y 0) =>
    (InfoTheory.Bridge.prefixVec i (fun r => (u r).1), (fun r => (u r).2, f (fun r => (u r).1)))
  have h := condEntropy_eq_of_product_kernel Pn e base (fun u r => W (u r).1)
    (Fin.castLEEmb (Nat.le_of_lt i.2)) (fun u => (u i).1) c
    (fun t r => W (t.1 r)) hpmf (fun _ _ => rfl)
  let ePair : (Fin i.1 → Y 1 × Y 2) ≃ ((Fin i.1 → Y 1) × (Fin i.1 → Y 2)) :=
    { toFun := fun t => (fun r => (t r).1, fun r => (t r).2)
      invFun := fun t r => (t.1 r, t.2 r)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hOrd := condEntropy_map_prodCongr
    (Pn.map (fun z => ((z i).1, (InfoTheory.Bridge.prefixVec i (fun r => ((z r).2 1, (z r).2 2)), c (e z).1))))
    (Equiv.refl _) (Equiv.prodCongr ePair (Equiv.refl _))
  rw [InfoTheory.Bridge.map_comp_eq] at hOrd
  exact hOrd.trans h

/-! ### 3. Reusable Single-Stage & Two-Stage `RmBounded` Builders -/

lemma pushforward_info_le_input {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V]
    (ν : ProbDist V) (r : V → ProbDist X) (q : ProbDist X)
    (havg : ∀ x, q.pmf x = ∑ v, ν.pmf v * (r v).pmf x) (W : Channel X Y) :
    shannonEntropy (pushforward q W) - ∑ v, ν.pmf v * shannonEntropy (pushforward (r v) W) ≤
      shannonEntropy q - ∑ v, ν.pmf v * shannonEntropy (r v) :=
  pushforward_mixture_gain_le_input ν r q havg W

/-- The less-noisy ordering compares the entropy gains of any finite input mixture. -/
lemma pushforward_info_le_of_lessNoisy {X B C V : Type} [Fintype X] [Fintype B] [Fintype C] [Fintype V]
    (WB : Channel X B) (WC : Channel X C) (hln : LessNoisy WB WC)
    (ν : ProbDist V) (r : V → ProbDist X) (q : ProbDist X)
    (havg : ∀ x, q.pmf x = ∑ v, ν.pmf v * (r v).pmf x) :
    shannonEntropy (pushforward q WC) - ∑ v, ν.pmf v * shannonEntropy (pushforward (r v) WC) ≤
      shannonEntropy (pushforward q WB) - ∑ v, ν.pmf v * shannonEntropy (pushforward (r v) WB) := by
  classical
  let Q : Channel X V := fun x =>
    if hx : 0 < q.pmf x then
      { pmf := fun v => (ν.pmf v * (r v).pmf x) / q.pmf x
        nonneg := fun v => div_nonneg (mul_nonneg (ν.nonneg v) ((r v).nonneg x)) hx.le
        sum_one := by rw [← Finset.sum_div, ← havg x, div_self hx.ne'] }
    else ν
  have hQ (x : X) (v : V) : q.pmf x * (Q x).pmf v = ν.pmf v * (r v).pmf x := by
    by_cases hx : 0 < q.pmf x
    · dsimp only [Q]
      rw [dif_pos hx]
      exact mul_div_cancel₀ _ hx.ne'
    · have hzero : q.pmf x = 0 := le_antisymm (not_lt.mp hx) (q.nonneg x)
      have hr : ν.pmf v * (r v).pmf x ≤ q.pmf x := by
        rw [havg x]
        exact Finset.single_le_sum (fun u _ => mul_nonneg (ν.nonneg u) ((r u).nonneg x)) (Finset.mem_univ v)
      rw [hzero, zero_mul]
      exact (le_antisymm (hr.trans_eq hzero) (mul_nonneg (ν.nonneg v) ((r v).nonneg x))).symm
  have hEval {T : Type} [Fintype T] (W : Channel X T) :
      mutualInfo ((coupleAux (jointOfChannel q W) Q).map (fun t => (t.1, t.2.2))) =
        shannonEntropy (pushforward q W) -
          ∑ v, ν.pmf v * shannonEntropy (pushforward (r v) W) := by
    let rW : Channel V T := fun v => pushforward (r v) W
    have hj : (coupleAux (jointOfChannel q W) Q).map (fun t => (t.1, t.2.2)) =
        jointOfChannel ν rW := by
      apply ProbDist.ext_pmf
      funext ⟨v, y⟩
      dsimp only [ProbDist.map, coupleAux, jointOfChannel, rW, pushforward, ProbDist.snd]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
      · rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte]
          calc
            _ = (q.pmf x * (Q x).pmf v) * (W x).pmf y := by ring
            _ = _ := by rw [hQ x v]; ring
        · intro y' _ hne
          simp [hne]
        · simp
      · intro v' _ hne
        exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · simp
    have hMarg : (jointOfChannel ν rW).snd = pushforward q W := by
      apply ProbDist.ext_pmf
      funext y
      dsimp only [rW, pushforward, jointOfChannel, ProbDist.snd]
      simp_rw [havg, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by ring
    have hfac (v : V) (y : T) : (jointOfChannel ν rW).pmf (v, y) =
        (jointOfChannel ν rW).fst.pmf v * (rW v).pmf y := by
      rw [jointOfChannel_fst]
      rfl
    rw [hj]
    unfold mutualInfo
    rw [shannonEntropy_eq_add_kernel _ rW hfac, jointOfChannel_fst, hMarg]
    dsimp only [rW]
    ring
  have h := hln q V Q
  exact (hEval WC).symm.le.trans (h.trans_eq (hEval WB))

/-- Evaluating a linear entropy objective commutes with a finite mixture of scores. -/
lemma linearEntropyObj_average {m : ℕ} {X U : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype U] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ)
    (μ : ProbDist U) (q : U → ProbDist X) :
    (∑ u, μ.pmf u * linearEntropyObj P w (q u)) =
      w 0 * (∑ u, μ.pmf u * shannonEntropy (q u)) +
        ∑ j : Fin m, w j.succ *
          (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P j))) := by
  unfold linearEntropyObj
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma dot_singleAuxPoint_average {m : ℕ} {X U : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype U] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ)
    (μ : ProbDist U) (q : U → ProbDist X) (Q : Channel X U)
    (hHX : condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))) =
      ∑ u, μ.pmf u * shannonEntropy (q u))
    (hHY : ∀ j, condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1))) =
      ∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P j))) :
    dot w (singleAuxPoint P Q) = ∑ u, μ.pmf u * linearEntropyObj P w (q u) := by
  rw [dot, Fin.sum_univ_succ, linearEntropyObj_average]
  simp only [singleAuxPoint, Fin.cases_zero, Fin.cases_succ]
  rw [hHX]
  simp_rw [hHY]

/-- The nested average is the same weighted combination of its conditional entropies. -/
lemma linearEntropyObj_nested_average {m : ℕ} {X U V : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype U] [Fintype V] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ)
    (μ : ProbDist U) (ν : U → ProbDist V) (r : U → V → ProbDist X) :
    (∑ u, μ.pmf u * ∑ v, (ν u).pmf v * linearEntropyObj P w (r u v)) =
      w 0 * (∑ u, μ.pmf u * ∑ v, (ν u).pmf v * shannonEntropy (r u v)) +
        ∑ j : Fin m, w j.succ *
          (∑ u, μ.pmf u * ∑ v, (ν u).pmf v * shannonEntropy (pushforward (r u v) (sourceChannel P j))) := by
  simp_rw [linearEntropyObj_average, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem linearEntropyObj_mixture_gap {m : ℕ} {X U V : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype U] [Fintype V] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ)
    (μ : ProbDist U) (q : U → ProbDist X) (ν : U → ProbDist V) (r : U → V → ProbDist X) :
    (∑ u, μ.pmf u * linearEntropyObj P w (q u)) -
        (∑ u, μ.pmf u * ∑ v, (ν u).pmf v * linearEntropyObj P w (r u v)) =
      dot w (Fin.cases
        (∑ u, μ.pmf u * (shannonEntropy (q u) - ∑ v, (ν u).pmf v * shannonEntropy (r u v)))
        (fun j => ∑ u, μ.pmf u * (shannonEntropy (pushforward (q u) (sourceChannel P j)) -
          ∑ v, (ν u).pmf v * shannonEntropy (pushforward (r u v) (sourceChannel P j))))) := by
  rw [linearEntropyObj_average, linearEntropyObj_nested_average, dot, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

lemma linearEntropyObj_weight_add {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w w' : Fin (m + 1) → ℝ) (q : ProbDist X) :
    linearEntropyObj P (w + w') q = linearEntropyObj P w q + linearEntropyObj P w' q := by
  unfold linearEntropyObj
  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem mixture_channel_entropy_gain_nonneg {X T V : Type}
    [Fintype X] [Fintype T] [Fintype V] (ν : ProbDist V) (r : V → ProbDist X)
    (q : ProbDist X) (havg : ∀ x, q.pmf x = ∑ v, ν.pmf v * (r v).pmf x)
    (W : Channel X T) :
    0 ≤ shannonEntropy (pushforward q W) -
      ∑ v, ν.pmf v * shannonEntropy (pushforward (r v) W) := by
  let J := jointOfChannel ν (fun v => pushforward (r v) W)
  have hMarg : J.snd = pushforward q W := by
    apply ProbDist.ext_pmf
    funext y
    dsimp only [J, pushforward, jointOfChannel, ProbDist.snd]
    simp_rw [havg, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by ring
  have hfac (v : V) (y : T) : J.pmf (v, y) =
      J.fst.pmf v * (pushforward (r v) W).pmf y := by
    dsimp only [J]
    rw [jointOfChannel_fst]
    rfl
  have hn := InfoTheory.Bridge.mutualInfo_nonneg J
  unfold mutualInfo at hn
  rw [shannonEntropy_eq_add_kernel _ _ hfac, hMarg] at hn
  dsimp only [J] at hn
  rw [jointOfChannel_fst] at hn
  linarith only [hn]


/-- Build a 1-stage `RmBounded P 1 (|X| + 1)` point from `(μ, q)` with `c = ![0, I(Y_{j₀}; W), H(X|W) + I(Y_{j₀}; W)]`. -/
lemma singleStage_binned_RmBounded1 {X U : Type} {Y : Fin 3 → Type}
    [Fintype X] [Fintype U] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (μ : ProbDist U) (q : U → ProbDist X)
    (havg : ∀ x : X, P.fst.pmf x = ∑ u, μ.pmf u * (q u).pmf x) (j₀ : Fin 3)
    (hcard : Fintype.card U ≤ Fintype.card X + 1 := by simp) :
    let HWX := ∑ u, μ.pmf u * shannonEntropy (q u)
    let HWY : Fin 3 → ℝ := fun j => ∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P j))
    let Ij0 := sourceHY P j₀ - HWY j₀
    ∃ v ∈ RmBounded P 1 (Fintype.card X + 1),
      v 0 = HWX + Ij0 ∧
      (∀ j : Fin 3, v j.succ ≤ HWY j + Ij0) ∧
      (∀ j : Fin 3, sourceHY P j - HWY j ≤ Ij0 → sourceHY P j ≤ v j.succ) ∧
      (∀ j : Fin 3, Ij0 ≤ sourceHY P j - HWY j → HWY j + Ij0 ≤ v j.succ) := by
  classical
  intro HWX HWY Ij0
  haveI : Nonempty U := probDist_nonempty μ
  obtain ⟨Q, hHX, hHY⟩ :=
    exists_source_channel_of_convex_decomp P μ.pmf μ.nonneg μ.sum_one q (fun x => (havg x).symm)
  obtain ⟨C, hcardC, hHX_C, hHY_C⟩ := mixture_to_NestedChain1 P μ q havg
  have hMarg {A : Type} [Fintype A] (g : X × (∀ j : Fin 3, Y j) → A) :
      C.joint.map (fun t => g t.2) = P.map g := by
    have h := congrArg (ProbDist.map g) C.margXY
    rw [InfoTheory.Bridge.map_comp_eq] at h
    exact h
  have hHY0_C (j : Fin 3) :
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) = sourceHY P j := by
    let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; rfl)
    have h := condEntropy_map_prodCongr
      (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) (Equiv.refl _) e0
    rw [InfoTheory.Bridge.map_comp_eq] at h
    change condEntropy (C.joint.map (fun t => (t.2.2 j, ()))) = _ at h
    rw [condEntropy_const_unit, hMarg (fun t => t.2 j)] at h
    exact h.symm
  have hHY2_C (j : Fin 3) :
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) = sourceHYGivenX P j := by
    let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; rfl)
    have h := condEntropy_map_prodCongr
      (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) (Equiv.refl _) eX
    rw [InfoTheory.Bridge.map_comp_eq] at h
    change condEntropy (C.joint.map (fun t => (t.2.2 j, t.2.1))) = _ at h
    rw [hMarg (fun t => (t.2 j, t.1))] at h
    exact h.symm
  have hStage1 (j : Fin 3) :
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) = HWY j :=
    hHY_C j
  have hI_nn : 0 ≤ Ij0 := by
    apply sub_nonneg.mpr
    change HWY j₀ ≤ sourceHY P j₀
    rw [← hStage1 j₀]
    have hle := condEntropy_le_shannonEntropy (C.joint.map (fun t => (t.2.2 j₀, C.stageVal 1 t)))
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq] at hle
    change _ ≤ shannonEntropy (C.joint.map (fun t => t.2.2 j₀)) at hle
    rw [hMarg (fun t => t.2 j₀)] at hle
    exact hle
  have hstep0 : C.stageStepInfo 0 = shannonEntropy P.fst - HWX := by
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_eq_condEntropy_sub']
    simp_rw [InfoTheory.Bridge.map_comp_eq]
    let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; rfl)
    have h0 := condEntropy_map_prodCongr
      (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) (Equiv.refl _) e0
    rw [InfoTheory.Bridge.map_comp_eq] at h0
    change condEntropy (C.joint.map (fun t => (t.2.1, ()))) = _ at h0
    rw [condEntropy_const_unit, hMarg Prod.fst, ← fst_eq_map] at h0
    have h1 := condEntropy_map_prodCongr
      (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t))))
      (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) e0).trans (Equiv.prodPUnit _))
    rw [InfoTheory.Bridge.map_comp_eq] at h1
    change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) = _ at h1
    change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) -
      condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t)))) = _
    rw [← h0, ← h1, hHX_C]
  have hstep1 : C.stageStepInfo 1 = HWX := by
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_eq_condEntropy_sub']
    simp_rw [InfoTheory.Bridge.map_comp_eq]
    have h0 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) = 0 := by
      let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; rfl)
      let M := C.joint.map (fun t => (C.stageVal 2 t, C.stageVal 1 t))
      have hmap : M.map (fun t => (eX t.1, t)) =
          C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t))) := by
        dsimp only [M]
        rw [InfoTheory.Bridge.map_comp_eq]
        rfl
      rw [← hmap]
      exact condEntropy_eq_zero_of_det M (fun t => eX t.1)
    change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) -
      condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) = _
    rw [hHX_C, h0, sub_zero]
  have hIj0_le : Ij0 ≤ shannonEntropy P.fst - HWX := by
    have hp := pushforward_info_le_input μ q P.fst havg (sourceChannel P j₀)
    have hpf : pushforward P.fst (sourceChannel P j₀) = P.map (fun t => t.2 j₀) := by
      have h := congrArg ProbDist.snd (sourceChannel_joint P j₀)
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq] at h
      exact h.symm
    rw [hpf] at hp
    exact hp
  let c : Fin 3 → ℝ := ![0, Ij0, HWX + Ij0]
  have hfeas : C.FeasibleCosts c := by
    refine ⟨rfl, fun s => ?_⟩
    fin_cases s
    · change 0 ≤ c 1 - c 0 ∧ c 1 - c 0 ≤ C.stageStepInfo 0
      rw [hstep0]; simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, sub_zero]
      exact ⟨hI_nn, hIj0_le⟩
    · change 0 ≤ c 2 - c 1 ∧ c 2 - c 1 ≤ C.stageStepInfo 1
      rw [hstep1]; simp only [c, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
      have hnn : 0 ≤ HWX := Finset.sum_nonneg fun u _ => mul_nonneg (μ.nonneg u) (shannonEntropy_nonneg _)
      exact ⟨by linarith, by linarith⟩
  have hsub_Y (j : Fin 3) : HWY j ≤ sourceHYGivenX P j + HWX := by
    dsimp only [HWY, HWX]
    rw [← hHY j, ← hHX]
    exact condEntropy_le_add_given_X_single P Q j
  refine ⟨C.tuple c, ⟨C, c, (fun s => by fin_cases s; exact hcardC.le.trans hcard), hfeas, rfl⟩, rfl,
    ?_, fun j hle => ?_, fun j hge => ?_⟩
  · intro j
    change Finset.univ.inf' Finset.univ_nonempty
      (fun s : Fin 3 => condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s) ≤ _
    refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))).trans ?_
    change _ + Ij0 ≤ _
    rw [hStage1 j]
  · change sourceHY P j ≤ Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s
    rw [Finset.le_inf'_iff]
    intro s _
    fin_cases s
    · change sourceHY P j ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) + 0
      rw [hHY0_C j, add_zero]
    · change sourceHY P j ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) + Ij0
      rw [hStage1 j]
      linarith only [hle]
    · change sourceHY P j ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) + (HWX + Ij0)
      rw [hHY2_C j]
      linarith only [hle, hsub_Y j]
  · change HWY j + Ij0 ≤ Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s
    rw [Finset.le_inf'_iff]
    intro s _
    fin_cases s
    · change HWY j + Ij0 ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) + 0
      rw [hHY0_C j, add_zero]
      linarith only [hge]
    · change HWY j + Ij0 ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) + Ij0
      rw [hStage1 j]
    · change HWY j + Ij0 ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) + (HWX + Ij0)
      rw [hHY2_C j]
      linarith only [hsub_Y j]

set_option maxHeartbeats 2600000 in
theorem partiallyDegraded_block_history_bounds {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (D23 : Channel (Y 1) (Y 2))
    (hdeg : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    {n K : ℕ} (f : (Fin n → X) → Fin K) :
  let Pdeg := partiallyDegradedCoupling P D23
    let Pn := prodDist Pdeg n
    let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
    let W_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
      (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2))
    let V_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
      (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 1),
       InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2))
    -- (1) H(Y_1^n | F) - H(Y_3^n | F) = ∑ i, (H(Y_{1,i} | W_i) - H(Y_{3,i} | W_i))
    condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
      condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) =
      ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
        condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) ∧
    -- (2) H(Y_1^n | F) - H(Y_2^n | F) = ∑ i, (H(Y_{1,i} | V_i) - H(Y_{2,i} | V_i))
    condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
      condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) =
      ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
        condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) ∧
    -- (3) H(X^n | F) - H(Y_2^n | F) ≤ ∑ i, (H(X_i | V_i) - H(Y_{2,i} | V_i))
    condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
      condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) ≤
      ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
        condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) ∧
    -- (4) H(X_i | V_i) - H(Y_{2,i} | V_i) ≤ H(X_i | W_i) - H(Y_{2,i} | W_i)
    (∀ i : Fin n,
      condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) - condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) ≤
      condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) - condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z)))) ∧
    -- (5) H(X^n | F) - H(Y_3^n | F) ≤ ∑ i, (H(X_i | W_i) - H(Y_{3,i} | W_i))
    condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
      condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ≤
      ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) -
        condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) ∧
    -- (6) ∑ i, H(Y_{3,i} | W_i) ≤ H(Y_3^n | F)
    ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z))) ≤
      condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ∧
    -- (7) ∑ i, H(Y_{2,i} | V_i) ≤ H(Y_2^n | F)
    ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) ≤
      condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) ∧
    -- (8) ∑ i, H(Y_{3,i} | V_i) ≤ H(Y_3^n | F)
    ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z))) ≤
      condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ∧
    -- (9) H(Y_1^n | F) ≤ n * sourceHY P 0
    condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) ≤ (n : ℝ) * sourceHY P 0 := by
  classical
  intro Pdeg
  have hPdeg_fst : Pdeg.fst = P.fst := partiallyDegradedCoupling_fst P D23
  have hPdeg_marg : ∀ j, Pdeg.map (fun t => (t.1, t.2 j)) = P.map (fun t => (t.1, t.2 j)) :=
    partiallyDegradedCoupling_marg P D23 hdeg
  intro Pn F W_i V_i
  have hcoord_X : ∀ i : Fin n, Pn.map (fun z => (z i).1) = P.fst := fun i => by
    have := congrArg (fun d => d.map Prod.fst) (prodDist_eval Pdeg n i)
    rw [InfoTheory.Bridge.map_comp_eq, ← fst_eq_map, hPdeg_fst] at this; exact this
  have hcoord_Y : ∀ (j : Fin 3) (i : Fin n), Pn.map (fun z => (z i).2 j) = P.map (fun t => t.2 j) := fun j i => by
    have := congrArg (fun d => d.map (fun t : X × (∀ l : Fin 3, Y l) => t.2 j)) (prodDist_eval Pdeg n i)
    rw [InfoTheory.Bridge.map_comp_eq] at this
    have h2 := congrArg (fun d => d.map Prod.snd) (hPdeg_marg j)
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h2
    exact this.trans h2
  have hmark_G : ∀ {G : Type} [Fintype G] (i : Fin n) (g : (Fin n → X × (∀ j : Fin 3, Y j)) → G)
      (hg : ∀ z₁ z₂, (∀ r, (z₁ r).1 = (z₂ r).1) → (∀ r ≠ i, (z₁ r).2 = (z₂ r).2) → g z₁ = g z₂)
      (j : Fin 3) v x y,
      (Pn.map (fun z => (g z, (z i).1, (z i).2 j))).pmf (v, x, y) =
        (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) * (sourceChannel P j x).pmf y := by
    intro G _ i g hg j v x y
    refine (prodDist_otherCoords_markov Pdeg i g hg j v x y).trans ?_
    by_cases hx0 : 0 < P.fst.pmf x
    · congr 1
      have h1 := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint Pdeg j)
      have h2 := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint P j)
      rw [hPdeg_marg j] at h1; rw [h1] at h2
      dsimp only [jointOfChannel] at h2; rw [hPdeg_fst] at h2
      exact mul_left_cancel₀ hx0.ne' h2
    · have hpx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp hx0) (P.fst.nonneg x)
      have hle : (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) ≤ P.fst.pmf x := by
        rw [← hcoord_X i]; have h2 : (Pn.map (fun z => (g z, (z i).1))).snd = Pn.map (fun z => (z i).1) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [← h2]; exact Finset.single_le_sum (fun v' _ => ProbDist.nonneg _ (v', x)) (Finset.mem_univ v)
      have hvx0 : (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) = 0 := le_antisymm (by linarith) (ProbDist.nonneg _ _)
      rw [hvx0, zero_mul, zero_mul]
  have hmark_V : ∀ i j v x y, (Pn.map (fun z => (V_i i z, (z i).1, (z i).2 j))).pmf (v, x, y) =
      (Pn.map (fun z => (V_i i z, (z i).1))).pmf (v, x) * (sourceChannel P j x).pmf y := fun i =>
    hmark_G i (V_i i) (fun z₁ z₂ hx hy => by
      dsimp only [V_i, F, InfoTheory.Bridge.prefixVec, InfoTheory.Bridge.suffixVec]
      refine Prod.ext (congrArg f (funext hx)) (Prod.ext (funext fun r => ?_) (Prod.ext (funext fun r => ?_) (funext fun r => ?_)))
      · exact congrFun (hy ⟨r.1, lt_trans r.2 i.2⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 0
      · exact congrFun (hy ⟨i.1 + 1 + r.1, by have := r.2; have := i.2; omega⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 1
      · exact congrFun (hy ⟨i.1 + 1 + r.1, by have := r.2; have := i.2; omega⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 2)
  have hmark_W : ∀ i j v x y, (Pn.map (fun z => (W_i i z, (z i).1, (z i).2 j))).pmf (v, x, y) =
      (Pn.map (fun z => (W_i i z, (z i).1))).pmf (v, x) * (sourceChannel P j x).pmf y := fun i =>
    hmark_G i (W_i i) (fun z₁ z₂ hx hy => by
      dsimp only [W_i, F, InfoTheory.Bridge.prefixVec, InfoTheory.Bridge.suffixVec]
      refine Prod.ext (congrArg f (funext hx)) (Prod.ext (funext fun r => ?_) (funext fun r => ?_))
      · exact congrFun (hy ⟨r.1, lt_trans r.2 i.2⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 0
      · exact congrFun (hy ⟨i.1 + 1 + r.1, by have := r.2; have := i.2; omega⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 2)
  -- Helper for Csiszár diff on (Y_0, Y_j)
  have hcsi_0j : ∀ (j : Fin 3),
      condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
      condEntropy (Pn.map (fun z => (fun i => (z i).2 j, F z))) =
      ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 j))))) -
        condEntropy (Pn.map (fun z => ((z i).2 j, (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 j)))))) := fun j => by
    exact condEntropy_diff_csiszar_prodDist Pdeg F (fun t => t.2 0) (fun t => t.2 j)
  -- Helper for H(Y_j^n | X^n, F) = n * H(Y_j | X)
  have hYj_given_XF : ∀ j : Fin 3,
      condEntropy (Pn.map (fun z => (fun r => (z r).2 j, (fun r => (z r).1, F z)))) =
      (n : ℝ) * condEntropy ((P.map (fun t => (t.1, t.2 j))).map Prod.swap) := fun j => by
    have hdrop : condEntropy (Pn.map (fun z => (fun r => (z r).2 j, (fun r => (z r).1, F z)))) =
        condEntropy (Pn.map (fun z => (fun r => (z r).2 j, fun r => (z r).1))) := by
      apply le_antisymm
      · have := InfoTheory.Bridge.condEntropy_le_map_right (Pn.map (fun z => (fun r => (z r).2 j, (fun r => (z r).1, F z)))) Prod.fst
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
      · have := InfoTheory.Bridge.condEntropy_le_map_right (Pn.map (fun z => (fun r => (z r).2 j, fun r => (z r).1))) (fun xs => (xs, f xs))
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
    rw [hdrop]
    have hP0 : Pn.map (fun z => (fun r => (z r).2 j, fun r => (z r).1)) =
        (prodDist (P.map (fun t => (t.2 j, t.1))) n).map (fun w => (fun r => (w r).1, fun r => (w r).2)) := by
      have h1 := (prodDist_map Pdeg (fun t => (t.2 j, t.1)) n).symm
      have h2 : Pdeg.map (fun t => (t.2 j, t.1)) = P.map (fun t => (t.2 j, t.1)) := by
        have := congrArg (fun d => d.map Prod.swap) (hPdeg_marg j)
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at this; exact this
      rw [h2] at h1; rw [h1, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hP0, condEntropy_prodDist_pair]
    have hsw : (P.map (fun t => (t.1, t.2 j))).map Prod.swap = P.map (fun t => (t.2 j, t.1)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hsw]
  -- Helper for H(Y_{j,i} | X_i, G_i) = H(Y_j | X)
  have hG_markov_ent : ∀ {G : Type} [Fintype G] (i : Fin n) (g : (Fin n → X × (∀ j : Fin 3, Y j)) → G)
      (j : Fin 3)
      (hmg : ∀ v x y, (Pn.map (fun z => (g z, (z i).1, (z i).2 j))).pmf (v, x, y) =
        (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) * (sourceChannel P j x).pmf y),
      condEntropy (Pn.map (fun z => ((z i).2 j, ((z i).1, g z)))) =
      condEntropy ((P.map (fun t => (t.1, t.2 j))).map Prod.swap) := by
    intro G _ i g j hmg
    have hfac : ∀ y v x, (Pn.map (fun z => ((z i).2 j, g z, (z i).1))).pmf (y, v, x) =
        ((Pn.map (fun z => ((z i).2 j, g z, (z i).1))).map (fun t => (t.2.1, t.2.2))).pmf (v, x) *
        (sourceChannel P j x).pmf y := fun y v x => by
      rw [InfoTheory.Bridge.map_comp_eq]
      have h1 : (Pn.map (fun z => ((z i).2 j, g z, (z i).1))).pmf (y, v, x) =
          (Pn.map (fun z => (g z, (z i).1, (z i).2 j))).pmf (v, x, y) := by
        dsimp only [ProbDist.map]; refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : ((z i).2 j, g z, (z i).1) = (y, v, x)
        · have h' : (g z, (z i).1, (z i).2 j) = (v, x, y) :=
            Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj h).1)
          rw [if_pos h, if_pos h']
        · have h' : (g z, (z i).1, (z i).2 j) ≠ (v, x, y) := fun hc => h
            (Prod.ext (Prod.mk.inj (Prod.mk.inj hc).2).2 (Prod.ext (Prod.mk.inj hc).1 (Prod.mk.inj (Prod.mk.inj hc).2).1))
          rw [if_neg h, if_neg h']
      rw [h1]; exact hmg v x y
    have hce := condEntropy_eq_channel_of_factor (Pn.map (fun z => ((z i).2 j, g z, (z i).1))) (sourceChannel P j) hfac
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hce
    change condEntropy (Pn.map (fun z => ((z i).2 j, ((z i).1, g z)))) =
      ∑ x : X, (Pn.map (fun z => (z i).1)).pmf x * shannonEntropy (sourceChannel P j x) at hce
    rw [hce, hcoord_X i]
    have hfst : (jointOfChannel P.fst (sourceChannel P j)).fst = P.fst := by
      apply ProbDist.ext_pmf; funext x'; dsimp only [ProbDist.fst, jointOfChannel]
      rw [← Finset.mul_sum, (sourceChannel P j x').sum_one, mul_one]
    have hJ := shannonEntropy_eq_add_kernel (jointOfChannel P.fst (sourceChannel P j)) (sourceChannel P j)
      (fun x y => by rw [hfst]; rfl)
    rw [hfst] at hJ
    have hce0 : condEntropy ((P.map (fun t => (t.1, t.2 j))).map Prod.swap) =
        shannonEntropy (jointOfChannel P.fst (sourceChannel P j)) - shannonEntropy P.fst := by
      rw [sourceChannel_joint P j]; unfold condEntropy
      have hsw := InfoTheory.Bridge.shannonEntropy_map_injective (jointOfChannel P.fst (sourceChannel P j))
        (f := Prod.swap) (fun _ _ h => Prod.swap_injective h)
      have hsnd : ((jointOfChannel P.fst (sourceChannel P j)).map Prod.swap).snd = P.fst := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
        exact (fst_eq_map _).symm.trans hfst
      rw [hsw, hsnd]
    linarith
  -- Helper for reverse chain rule: ∑ i, H(Y_{j,i} | G_i) ≤ H(Y_j^n | F) when (F, Y_{j,>i}) is a function of G_i!
  have hrev_le : ∀ (j : Fin 3) {G : Fin n → Type} [∀ i, Fintype (G i)] (g : (i : Fin n) → (Fin n → X × (∀ l : Fin 3, Y l)) → G i)
      (proj : ∀ i : Fin n, G i → (Fin K × (Fin (n - 1 - i.1) → Y j)))
      (hproj : ∀ i z, proj i (g i z) = (F z, InfoTheory.Bridge.suffixVec i (fun r => (z r).2 j))),
      ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 j, g i z))) ≤
      condEntropy (Pn.map (fun z => (fun i => (z i).2 j, F z))) := by
    intro j G _ g proj hproj
    rw [condEntropy_pi_eq_sum_suffix]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [InfoTheory.Bridge.map_comp_eq]
    have h := InfoTheory.Bridge.condEntropy_le_map_right
      (Pn.map (fun z => ((z i).2 j, g i z))) (fun v => ((proj i v).2, (proj i v).1))
    rw [InfoTheory.Bridge.map_comp_eq] at h
    change condEntropy (Pn.map (fun z => ((z i).2 j, g i z))) ≤
      condEntropy (Pn.map (fun z => ((z i).2 j, ((proj i (g i z)).2, (proj i (g i z)).1)))) at h
    simp_rw [hproj] at h
    exact h
  refine ⟨hcsi_0j 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) H(Y_1^n|F) - H(Y_2^n|F) = ∑ (H(Y_{1,i}|V_i) - H(Y_{2,i}|V_i)) via hcsi_0j 1 + prodDist_deg_drop_Y3_suffix!
    rw [hcsi_0j 1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prodDist_deg_drop_Y3_suffix P D23 f i 0 (by decide),
        prodDist_deg_drop_Y3_suffix P D23 f i 1 (by decide)]
  · -- (3) H(X^n|F) - H(Y_2^n|F) ≤ ∑ (H(X_i|V_i) - H(Y_{2,i}|V_i))
    refine degraded_diff_le_ext (Ω := Fin n → X × (∀ j : Fin 3, Y j))
      (F := Fin K) (A := X) (B := Y 1) (n := n) Pn (P.map (fun t => (t.1, t.2 1)))
      F (fun z i => (z i).1) (fun z i => (z i).2 1) ?_
      (fun i => (Fin i.1 → Y 0) × (Fin (n - 1 - i.1) → Y 2))
      (fun i => Fin K × (Fin i.1 → Y 0) × (Fin (n - 1 - i.1) → Y 1) × (Fin (n - 1 - i.1) → Y 2))
      (fun i z => (InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2)))
      V_i (fun i => prodDist_deg_Y1pref_Y3suff_indep P D23 f i)
      (fun i => ⟨fun p => (p.2.2.2, p.1.1, InfoTheory.Bridge.suffixVec i p.2.2.1, p.1.2), fun _ => rfl⟩)
      (fun i => hG_markov_ent i (V_i i) 1 (hmark_V i 1))
    exact hYj_given_XF 1
  · intro i
    have hV := condEntropy_sub_eq_cond_sub (Pn.map (fun z => ((z i).1, (z i).2 1, V_i i z)))
    have hW := condEntropy_sub_eq_cond_sub (Pn.map (fun z => ((z i).1, (z i).2 1, W_i i z)))
    simp only [InfoTheory.Bridge.map_comp_eq] at hV hW
    change condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
      condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) =
        condEntropy (Pn.map (fun z => ((z i).1, ((z i).2 1, V_i i z)))) -
          condEntropy (Pn.map (fun z => ((z i).2 1, ((z i).1, V_i i z)))) at hV
    change condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) -
      condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z))) =
        condEntropy (Pn.map (fun z => ((z i).1, ((z i).2 1, W_i i z)))) -
          condEntropy (Pn.map (fun z => ((z i).2 1, ((z i).1, W_i i z)))) at hW
    rw [hV, hW, hG_markov_ent i (V_i i) 1 (hmark_V i 1),
      hG_markov_ent i (W_i i) 1 (hmark_W i 1)]
    apply sub_le_sub_right
    have h := InfoTheory.Bridge.condEntropy_le_map_right
      (Pn.map (fun z => ((z i).1, ((z i).2 1, V_i i z))))
      (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.2))
    rw [InfoTheory.Bridge.map_comp_eq] at h
    exact h
  · -- (5) H(X^n|F) - H(Y_3^n|F) ≤ ∑ (H(X_i|W_i) - H(Y_{3,i}|W_i))
    refine degraded_diff_le_ext (Ω := Fin n → X × (∀ j : Fin 3, Y j))
      (F := Fin K) (A := X) (B := Y 2) (n := n) Pn (P.map (fun t => (t.1, t.2 2)))
      F (fun z i => (z i).1) (fun z i => (z i).2 2) ?_
      (fun i => Fin i.1 → Y 0)
      (fun i => Fin K × (Fin i.1 → Y 0) × (Fin (n - 1 - i.1) → Y 2))
      (fun i z => InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0))
      W_i (fun i => prodDist_deg_Y1_prefix_indep P D23 f i 2 (by decide))
      (fun i => ⟨fun p => (p.2.2.2, p.1, InfoTheory.Bridge.suffixVec i p.2.2.1), fun _ => rfl⟩)
      (fun i => hG_markov_ent i (W_i i) 2 (hmark_W i 2))
    exact hYj_given_XF 2
  · -- (6) ∑ H(Y_{3,i}|W_i) ≤ H(Y_3^n|F)
    exact hrev_le 2 W_i (fun _ v => (v.1, v.2.2)) (fun _ _ => rfl)
  · -- (7) ∑ H(Y_{2,i}|V_i) ≤ H(Y_2^n|F)
    exact hrev_le 1 V_i (fun _ v => (v.1, v.2.2.1)) (fun _ _ => rfl)
  · -- (8) ∑ H(Y_{3,i}|V_i) ≤ H(Y_3^n|F)
    exact hrev_le 2 V_i (fun _ v => (v.1, v.2.2.2)) (fun _ _ => rfl)
  · -- (9) H(Y_1^n|F) ≤ n * sourceHY P 0
    have hle := condEntropy_le_shannonEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z)))
    have hfst : (Pn.map (fun z => (fun i => (z i).2 0, F z))).fst = prodDist (P.map (fun t => t.2 0)) n := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      have := (prodDist_map Pdeg (fun t => t.2 0) n).symm
      have h2 := congrArg (fun d => d.map Prod.snd) (hPdeg_marg 0)
      rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h2
      change Pdeg.map (fun t => t.2 0) = P.map (fun t => t.2 0) at h2
      rw [h2] at this
      exact this.symm
    rw [hfst, shannonEntropy_prodDist] at hle; exact hle

end InfoTheory.PaperProofs.FourSourceEntropyBinning
