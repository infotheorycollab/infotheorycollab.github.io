import InfoTheory.Bridge.RateDistortion
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.UniversalIdentity
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SingleEditCompat

/-!
# Block-Partition Lower Bound for Conditional Edit Entropy at Uniform Input

Proves the reusable block-partition lower bound used in both Theorem 2 (Step 2) and
Theorem 3 (Part 1 achievability):
* `condEditEntropy_nonneg`: `0 ≤ condEditEntropy ...`.
* `condEditEntropy_uniform_superadd`: superadditivity of `condEditEntropy` at `ProbDist.uniform`.
* `condEditEntropy_uniform_single_block_ge`: single-block lower bound
  `m * (p_d + p_i) * (1 - p_d - p_i)^(m - 1) * c_n m ≤ H_{U_m}(E^m | X^m, Y)`.
* `condEditEntropy_uniform_block_ge`: for any `n, m` with `0 < m`,
  `(n / m) * m * (p_d + p_i) * (1 - p_d - p_i)^(m - 1) * c_n m ≤ H_{U_n}(E^n | X^n, Y)`.
-/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

private lemma probDist_map_comp' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (h : β → γ) : (P.map f).map h = P.map (h ∘ f) := by
  refine probDist_ext fun c => ?_
  unfold ProbDist.map; dsimp only
  have : ∀ b, (if h b = c then ∑ a, if f a = b then P.pmf a else 0 else 0) =
      ∑ a, if h b = c ∧ f a = b then P.pmf a else 0 := by
    intro b; split_ifs with hb
    · refine Finset.sum_congr rfl fun a _ => ?_; simp [hb]
    · symm; refine Finset.sum_eq_zero fun a _ => ?_; simp [hb]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h'; exact absurd (Finset.mem_univ _) h'

private lemma probDist_prod_map' {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁]
    [Fintype α₂] [Fintype β₂]
    (R₁ : ProbDist α₁) (R₂ : ProbDist α₂) (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) :
    (R₁.map f₁).prod (R₂.map f₂) = (R₁.prod R₂).map (Prod.map f₁ f₂) := by
  refine probDist_ext fun ⟨b1, b2⟩ => ?_
  unfold ProbDist.prod ProbDist.map
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  by_cases h1 : f₁ a1 = b1 <;> by_cases h2 : f₂ a2 = b2 <;> simp [h1, h2]

/-! ### Nonnegativity and pointwise representation of `condEntropy` -/

lemma condEditEntropy_nonneg (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    0 ≤ condEditEntropy pd pi hpd hpi hp n P :=
  condEntropy_nonneg _

/-- Pointwise formula for conditional entropy:
`H(A | B) = ∑ (a, b), if P(a, b) = 0 then 0 else P(a, b) * log₂(P_B(b) / P(a, b))`. -/
lemma condEntropy_eq_sum_log2_div {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) :
    condEntropy P =
      ∑ ab : α × β,
        if P.pmf ab = 0 then 0 else P.pmf ab * log2 (P.snd.pmf ab.2 / P.pmf ab) := by
  have hterm : ∀ ab : α × β,
      (if P.pmf ab = 0 then 0 else P.pmf ab * log2 (P.snd.pmf ab.2 / P.pmf ab)) =
        negPLogP (P.pmf ab) + (if P.snd.pmf ab.2 = 0 then 0 else P.pmf ab * log2 (P.snd.pmf ab.2)) := by
    intro ab
    by_cases h0 : P.pmf ab = 0
    · simp [h0, negPLogP]
    · have hpos : 0 < P.pmf ab := lt_of_le_of_ne (P.nonneg ab) (Ne.symm h0)
      have hle : P.pmf ab ≤ P.snd.pmf ab.2 := by
        unfold ProbDist.snd
        exact Finset.single_le_sum (fun a _ => P.nonneg (a, ab.2)) (Finset.mem_univ ab.1)
      have hspos : 0 < P.snd.pmf ab.2 := lt_of_lt_of_le hpos hle
      have hsne : P.snd.pmf ab.2 ≠ 0 := ne_of_gt hspos
      have hnotle : ¬ P.pmf ab ≤ 0 := not_le.mpr hpos
      simp only [h0, ↓reduceIte, hsne, negPLogP, hnotle]
      rw [log2, log2, log2, Real.log_div hsne h0]
      ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsnd : ∑ ab : α × β,
      (if P.snd.pmf ab.2 = 0 then 0 else P.pmf ab * log2 (P.snd.pmf ab.2)) =
      -shannonEntropy P.snd := by
    rw [Fintype.sum_prod_type_right]
    unfold shannonEntropy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : P.snd.pmf b = 0
    · simp [hb, negPLogP]
    · have hbpos : 0 < P.snd.pmf b := lt_of_le_of_ne (P.snd.nonneg b) (Ne.symm hb)
      have hnotle : ¬ P.snd.pmf b ≤ 0 := not_le.mpr hbpos
      simp only [hb, ↓reduceIte, negPLogP, hnotle]
      rw [← Finset.sum_mul]
      have hsum : (∑ a : α, P.pmf (a, b)) = P.snd.pmf b := rfl
      rw [hsum]
      ring
  rw [hsnd]
  unfold condEntropy shannonEntropy
  ring

/-- Each summand in `condEntropy_eq_sum_log2_div` is nonnegative. -/
lemma condEntropy_term_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) (ab : α × β) :
    0 ≤ (if P.pmf ab = 0 then 0 else P.pmf ab * log2 (P.snd.pmf ab.2 / P.pmf ab)) := by
  by_cases h0 : P.pmf ab = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < P.pmf ab := lt_of_le_of_ne (P.nonneg ab) (Ne.symm h0)
    have hle : P.pmf ab ≤ P.snd.pmf ab.2 := by
      unfold ProbDist.snd
      exact Finset.single_le_sum (fun a _ => P.nonneg (a, ab.2)) (Finset.mem_univ ab.1)
    have hdiv : 1 ≤ P.snd.pmf ab.2 / P.pmf ab := (one_le_div hpos).mpr hle
    exact mul_nonneg (le_of_lt hpos) (div_nonneg (Real.log_nonneg hdiv) (le_of_lt (Real.log_pos one_lt_two)))

/-! ### Conditional entropy of a product distribution -/

lemma shannonEntropy_prod_eq {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) :
    shannonEntropy (P.prod Q) = shannonEntropy P + shannonEntropy Q := by
  have hfst : (P.prod Q).fst = P := probDist_ext fun a => by
    unfold ProbDist.fst ProbDist.prod; dsimp only
    rw [← Finset.mul_sum, Q.sum_one, mul_one]
  have hsnd : (P.prod Q).snd = Q := probDist_ext fun b => by
    unfold ProbDist.snd ProbDist.prod; dsimp only
    rw [← Finset.sum_mul, P.sum_one, one_mul]
  have hmi : mutualInfo (P.prod Q) = 0 := by
    rw [mutualInfo_eq_klDivergence, hfst, hsnd]
    unfold klDivergence
    refine Finset.sum_eq_zero fun ab _ => ?_
    split_ifs with h
    · rfl
    · rw [div_self (ne_of_gt (lt_of_not_ge h)), log2, Real.log_one, zero_div, mul_zero]
  unfold mutualInfo at hmi
  rw [hfst, hsnd] at hmi
  linarith

lemma shannonEntropy_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (e : α ≃ β) :
    shannonEntropy (P.map e) = shannonEntropy P := by
  unfold shannonEntropy ProbDist.map
  dsimp only
  have hpmf : ∀ b : β, (∑ a : α, if e a = b then P.pmf a else 0) = P.pmf (e.symm b) := by
    intro b
    rw [Finset.sum_eq_single (e.symm b)]
    · simp
    · intro a _ ha
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (e.injective (h.trans (e.apply_symm_apply b).symm)) ha
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpmf]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

lemma condEntropy_prod_pair {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁]
    [Fintype α₂] [Fintype β₂]
    (P₁ : ProbDist (α₁ × β₁)) (P₂ : ProbDist (α₂ × β₂)) :
    condEntropy ((P₁.prod P₂).map (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))) =
      condEntropy P₁ + condEntropy P₂ := by
  let e : (α₁ × β₁) × (α₂ × β₂) ≃ (α₁ × α₂) × (β₁ × β₂) :=
    { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have h1 : shannonEntropy ((P₁.prod P₂).map e) = shannonEntropy P₁ + shannonEntropy P₂ := by
    rw [shannonEntropy_map_equiv, shannonEntropy_prod_eq]
  have hsnd : ((P₁.prod P₂).map e).snd = P₁.snd.prod P₂.snd := probDist_ext fun ⟨b1, b2⟩ => by
    unfold ProbDist.snd ProbDist.map ProbDist.prod
    dsimp only [e]
    rw [Fintype.sum_prod_type]
    have hsum : ∀ a1 a2,
        (∑ x : (α₁ × β₁) × (α₂ × β₂),
          if ((x.1.1, x.2.1), (x.1.2, x.2.2)) = ((a1, a2), (b1, b2))
          then P₁.pmf x.1 * P₂.pmf x.2 else 0) =
        P₁.pmf (a1, b1) * P₂.pmf (a2, b2) := by
      intro a1 a2
      rw [Finset.sum_eq_single ((a1, b1), (a2, b2))]
      · simp
      · intro x _ hx
        rw [if_neg]
        intro h
        apply hx
        rcases x with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ a1 : α₁, ∑ a2 : α₂, P₁.pmf (a1, b1) * P₂.pmf (a2, b2))
    · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
      simpa [ProbDist.prod] using hsum a1 a2
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.mul_sum]
  unfold condEntropy
  change shannonEntropy ((P₁.prod P₂).map e) - shannonEntropy ((P₁.prod P₂).map e).snd = _
  rw [h1, hsnd, shannonEntropy_prod_eq]
  ring

/-! ### Superadditivity of `condEditEntropy` at uniform input -/

private def finAddEquiv (n₁ n₂ : ℕ) (α : Type*) :
    (Fin n₁ → α) × (Fin n₂ → α) ≃ (Fin (n₁ + n₂) → α) where
  toFun := fun p => Fin.append p.1 p.2
  invFun := fun f => (fun i => f (Fin.castAdd n₂ i), fun j => f (Fin.natAdd n₁ j))
  left_inv := fun ⟨f1, f2⟩ => by
    apply Prod.ext <;> funext i
    · exact Fin.append_left f1 f2 i
    · exact Fin.append_right f1 f2 i
  right_inv := fun f => by
    funext k
    by_cases h : k.1 < n₁
    · have hk : k = Fin.castAdd n₂ ⟨k.1, h⟩ := Fin.ext rfl
      dsimp only
      conv_lhs => rw [hk]
      rw [Fin.append_left]
      exact congrArg f hk.symm
    · have hk : k = Fin.natAdd n₁ ⟨k.1 - n₁, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp only
      conv_lhs => rw [hk]
      rw [Fin.append_right]
      exact congrArg f hk.symm

private lemma list_ofFn_append {n₁ n₂ : ℕ} {α : Type*}
    (f₁ : Fin n₁ → α) (f₂ : Fin n₂ → α) :
    List.ofFn (Fin.append f₁ f₂) = List.ofFn f₁ ++ List.ofFn f₂ := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    rw [List.getElem_ofFn]
    by_cases hi : i < n₁
    · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
      have hk : (⟨i, h1⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨i, hi⟩ := Fin.ext rfl
      rw [hk, Fin.append_left]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      have hk : (⟨i, h1⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ ⟨i - n₁, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hk, Fin.append_right]
      congr 1; ext; simp

private def outAppend {n₁ n₂ : ℕ} (y₁ : OutType n₁) (y₂ : OutType n₂) : OutType (n₁ + n₂) :=
  ⟨⟨y₁.1.1 + y₂.1.1, by have h1 := y₁.1.2; have h2 := y₂.1.2; omega⟩,
   Fin.append y₁.2 y₂.2⟩

private lemma outType_ext_list {n : ℕ} {y₁ y₂ : OutType n}
    (h : List.ofFn y₁.2 = List.ofFn y₂.2) : y₁ = y₂ := by
  rcases y₁ with ⟨⟨k1, hk1⟩, f1⟩
  rcases y₂ with ⟨⟨k2, hk2⟩, f2⟩
  have hlen : k1 = k2 := by
    have := congrArg List.length h
    simpa using this
  subst hlen
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  have hi := congrArg (fun l => l[i.1]?) h
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
  exact hi

lemma idsOut_append {n₁ n₂ : ℕ}
    (x₁ : Fin n₁ → Bool) (e₁ : Fin n₁ → Edit) (r₁ : Fin n₁ → Bool × Bool)
    (x₂ : Fin n₂ → Bool) (e₂ : Fin n₂ → Edit) (r₂ : Fin n₂ → Bool × Bool) :
    idsOut (Fin.append x₁ x₂) (Fin.append e₁ e₂) (Fin.append r₁ r₂) =
      outAppend (idsOut x₁ e₁ r₁) (idsOut x₂ e₂ r₂) := by
  apply outType_ext_list
  rw [idsOut_toList, list_ofFn_append, list_ofFn_append, list_ofFn_append]
  dsimp only [outAppend]
  rw [list_ofFn_append, idsOut_toList, idsOut_toList]
  exact idsOutList_append _ _ _ _ _ _ (by simp) (by simp)

/-- Under uniform input, `idsJointDist` on `n₁ + n₂` is the image of the product of
`idsJointDist` on `n₁` and `n₂` under `Fin.append`. -/
lemma idsJointDist_uniform_add (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n₁ n₂ : ℕ) :
    idsJointDist pd pi hpd hpi hp (n₁ + n₂) (ProbDist.uniform) =
      ((idsJointDist pd pi hpd hpi hp n₁ ProbDist.uniform).prod
        (idsJointDist pd pi hpd hpi hp n₂ ProbDist.uniform)).map
        (fun p => (Fin.append p.1.1 p.2.1, Fin.append p.1.2.1 p.2.2.1,
                   Fin.append p.1.2.2 p.2.2.2)) := by
  let eX := finAddEquiv n₁ n₂ Bool
  let eE := finAddEquiv n₁ n₂ Edit
  let eR := finAddEquiv n₁ n₂ (Bool × Bool)
  refine probDist_ext fun ⟨x, e, r⟩ => ?_
  unfold ProbDist.map ProbDist.prod
  dsimp only
  let p0 := ((eX.symm x).1, (eE.symm e).1, (eR.symm r).1)
  let q0 := ((eX.symm x).2, (eE.symm e).2, (eR.symm r).2)
  rw [Finset.sum_eq_single (p0, q0)]
  · have hcond : (Fin.append p0.1 q0.1, Fin.append p0.2.1 q0.2.1, Fin.append p0.2.2 q0.2.2) =
        (x, e, r) := by
      refine Prod.ext (eX.apply_symm_apply x) (Prod.ext (eE.apply_symm_apply e) (eR.apply_symm_apply r))
    rw [if_pos hcond]
    unfold idsJointDist ProbDist.prod editDist iidDist editDist1 replDist ProbDist.uniform
    dsimp only [p0, q0, eE, finAddEquiv, Equiv.coe_fn_symm_mk]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
    have hprodE : (∏ i : Fin (n₁ + n₂), editProb1 pd pi (e i)) =
        (∏ i : Fin n₁, editProb1 pd pi (e (Fin.castAdd n₂ i))) *
        (∏ j : Fin n₂, editProb1 pd pi (e (Fin.natAdd n₁ j))) :=
      Fin.prod_univ_add (fun i => editProb1 pd pi (e i))
    rw [hprodE]
    push_cast
    simp only [pow_add]
    ring
  · intro pq _ hpq
    rw [if_neg]
    intro h
    apply hpq
    rcases pq with ⟨⟨x1, e1, r1⟩, ⟨x2, e2, r2⟩⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hx, he, hr⟩
    have hx' : (x1, x2) = eX.symm x := eX.eq_symm_apply.mpr hx
    have he' : (e1, e2) = eE.symm e := eE.eq_symm_apply.mpr he
    have hr' : (r1, r2) = eR.symm r := eR.eq_symm_apply.mpr hr
    simp only [Prod.mk.injEq, p0, q0]
    exact ⟨⟨congrArg Prod.fst hx', congrArg Prod.fst he', congrArg Prod.fst hr'⟩,
           ⟨congrArg Prod.snd hx', congrArg Prod.snd he', congrArg Prod.snd hr'⟩⟩
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Superadditivity of `condEditEntropy` at uniform input.** -/
theorem condEditEntropy_uniform_superadd (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n₁ n₂ : ℕ) :
    condEditEntropy pd pi hpd hpi hp n₁ ProbDist.uniform +
      condEditEntropy pd pi hpd hpi hp n₂ ProbDist.uniform ≤
      condEditEntropy pd pi hpd hpi hp (n₁ + n₂) ProbDist.uniform := by
  let P₁ := (idsJointDist pd pi hpd hpi hp n₁ ProbDist.uniform).map
    (fun t => (t.2.1, (t.1, idsOut t.1 t.2.1 t.2.2)))
  let P₂ := (idsJointDist pd pi hpd hpi hp n₂ ProbDist.uniform).map
    (fun t => (t.2.1, (t.1, idsOut t.1 t.2.1 t.2.2)))
  let Q := (P₁.prod P₂).map (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
  have hQ : condEntropy Q = condEntropy P₁ + condEntropy P₂ := condEntropy_prod_pair P₁ P₂
  let eE := finAddEquiv n₁ n₂ Edit
  let g : ((Fin n₁ → Bool) × OutType n₁) × ((Fin n₂ → Bool) × OutType n₂) →
      (Fin (n₁ + n₂) → Bool) × OutType (n₁ + n₂) :=
    fun b => (Fin.append b.1.1 b.2.1, outAppend b.1.2 b.2.2)
  have hstep1 : condEntropy Q ≤ condEntropy (Q.map (Prod.map id g)) :=
    condEntropy_le_map_right Q g
  let eFst : ((Fin n₁ → Edit) × (Fin n₂ → Edit)) × ((Fin (n₁ + n₂) → Bool) × OutType (n₁ + n₂)) ≃
      (Fin (n₁ + n₂) → Edit) × ((Fin (n₁ + n₂) → Bool) × OutType (n₁ + n₂)) :=
    Equiv.prodCongr eE (Equiv.refl _)
  have hstep2 : condEntropy (Q.map (Prod.map id g)) =
      condEntropy ((Q.map (Prod.map id g)).map eFst) := by
    have h1 : shannonEntropy ((Q.map (Prod.map id g)).map eFst) =
        shannonEntropy (Q.map (Prod.map id g)) := shannonEntropy_map_equiv _ eFst
    have h2 : ((Q.map (Prod.map id g)).map eFst).snd = (Q.map (Prod.map id g)).snd :=
      probDist_ext fun b => by
        unfold ProbDist.snd ProbDist.map
        dsimp only [eFst]
        have hcomm : ∀ x,
            (∑ ab : ((Fin n₁ → Edit) × (Fin n₂ → Edit)) × ((Fin (n₁ + n₂) → Bool) × OutType (n₁ + n₂)),
              if (eE ab.1, ab.2) = (x, b) then (Q.map (Prod.map id g)).pmf ab else 0) =
            (Q.map (Prod.map id g)).pmf (eE.symm x, b) := by
          intro x
          rw [Finset.sum_eq_single (eE.symm x, b)]
          · simp
          · intro ab _ hab
            rw [if_neg]
            intro h
            apply hab
            rcases ab with ⟨a, b'⟩
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨ha, rfl⟩
            exact Prod.ext (eE.symm_apply_eq.mpr ha.symm).symm rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ x : Fin (n₁ + n₂) → Edit, (Q.map (Prod.map id g)).pmf (eE.symm x, b))
        · refine Finset.sum_congr rfl fun x _ => ?_
          simpa [eFst, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, ProbDist.map] using hcomm x
        · exact Fintype.sum_equiv eE.symm _ _ (fun _ => rfl)
    unfold condEntropy
    rw [h1, h2]
  have hmap_eq : (Q.map (Prod.map id g)).map eFst =
      (idsJointDist pd pi hpd hpi hp (n₁ + n₂) ProbDist.uniform).map
        (fun t => (t.2.1, (t.1, idsOut t.1 t.2.1 t.2.2))) := by
    rw [idsJointDist_uniform_add]
    dsimp only [Q, P₁, P₂]
    rw [probDist_prod_map', probDist_map_comp', probDist_map_comp', probDist_map_comp', probDist_map_comp']
    congr 1
    funext ⟨⟨x1, e1, r1⟩, ⟨x2, e2, r2⟩⟩
    simp only [Function.comp, Prod.map, id, g, eFst, eE, finAddEquiv, Equiv.prodCongr_apply,
      Equiv.coe_fn_mk, Equiv.refl_apply, Prod.mk.injEq, true_and]
    exact (idsOut_append x1 e1 r1 x2 e2 r2).symm
  unfold condEditEntropy
  calc condEditEntropy pd pi hpd hpi hp n₁ ProbDist.uniform +
        condEditEntropy pd pi hpd hpi hp n₂ ProbDist.uniform
      = condEntropy Q := hQ.symm
    _ ≤ condEntropy (Q.map (Prod.map id g)) := hstep1
    _ = condEntropy ((Q.map (Prod.map id g)).map eFst) := hstep2
    _ = condEntropy ((idsJointDist pd pi hpd hpi hp (n₁ + n₂) ProbDist.uniform).map
          (fun t => (t.2.1, (t.1, idsOut t.1 t.2.1 t.2.2)))) := by rw [hmap_eq]

/-- Inductive corollary: `k * H_{U_m}(E^m | X^m, Y) ≤ H_{U_{k*m}}(E^{k*m} | X^{k*m}, Y)`. -/
lemma condEditEntropy_uniform_mul_le (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (k m : ℕ) :
    (k : ℝ) * condEditEntropy pd pi hpd hpi hp m ProbDist.uniform ≤
      condEditEntropy pd pi hpd hpi hp (k * m) ProbDist.uniform := by
  induction k with
  | zero =>
    simp [condEditEntropy_nonneg]
  | succ k ih =>
    have hadd : (k + 1) * m = k * m + m := Nat.succ_mul k m
    rw [hadd, Nat.cast_succ, add_mul, one_mul]
    have hsup := condEditEntropy_uniform_superadd pd pi hpd hpi hp (k * m) m
    linarith

/-- Monotonicity of `condEditEntropy` at uniform input: `n₁ ≤ n₂ → H_{U_{n₁}} ≤ H_{U_{n₂}}`. -/
lemma condEditEntropy_uniform_mono (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    condEditEntropy pd pi hpd hpi hp n₁ ProbDist.uniform ≤
      condEditEntropy pd pi hpd hpi hp n₂ ProbDist.uniform := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hd := condEditEntropy_nonneg pd pi hpd hpi hp d ProbDist.uniform
  linarith [condEditEntropy_uniform_superadd pd pi hpd hpi hp n₁ d]

/-! ### Single-block lower bound at uniform input -/

private def singleDel {m : ℕ} (j : Fin m) : Fin m → Edit :=
  fun i => if i = j then Edit.D else Edit.K

private def singleIns {m : ℕ} (j : Fin m) : Fin m → Edit :=
  fun i => if i = j then Edit.I else Edit.K

private lemma singleDel_injective {m : ℕ} : Function.Injective (@singleDel m) := by
  intro j₁ j₂ h
  have := congrFun h j₁
  simp only [singleDel, ↓reduceIte] at this
  by_contra hne
  rw [if_neg hne] at this
  exact Edit.noConfusion this

private lemma singleIns_injective {m : ℕ} : Function.Injective (@singleIns m) := by
  intro j₁ j₂ h
  have := congrFun h j₁
  simp only [singleIns, ↓reduceIte] at this
  by_contra hne
  rw [if_neg hne] at this
  exact Edit.noConfusion this

private lemma singleDel_ne_singleIns {m : ℕ} (j₁ j₂ : Fin m) :
    singleDel j₁ ≠ singleIns j₂ := by
  intro h
  have := congrFun h j₁
  simp only [singleDel, singleIns, ↓reduceIte] at this
  split_ifs at this <;> exact Edit.noConfusion this

private lemma singleDel_editCount {m : ℕ} (j : Fin m) :
    (Finset.univ.filter (fun i : Fin m => singleDel j i ≠ Edit.K)).card = 1 := by
  have h : Finset.univ.filter (fun i : Fin m => singleDel j i ≠ Edit.K) = {j} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, singleDel]
    by_cases hij : i = j <;> simp [hij]
  rw [h, Finset.card_singleton]

private lemma singleIns_editCount {m : ℕ} (j : Fin m) :
    (Finset.univ.filter (fun i : Fin m => singleIns j i ≠ Edit.K)).card = 1 := by
  have h : Finset.univ.filter (fun i : Fin m => singleIns j i ≠ Edit.K) = {j} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, singleIns]
    by_cases hij : i = j <;> simp [hij]
  rw [h, Finset.card_singleton]

private lemma editCount_one_iff {m : ℕ} (e : Fin m → Edit) :
    (Finset.univ.filter (fun i : Fin m => e i ≠ Edit.K)).card = 1 ↔
      (∃ j : Fin m, e = singleDel j) ∨ (∃ j : Fin m, e = singleIns j) := by
  constructor
  · intro h
    rw [Finset.card_eq_one] at h
    obtain ⟨j, hj⟩ := h
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin m => e i ≠ Edit.K) := by
      rw [hj]; exact Finset.mem_singleton_self j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
    have hother : ∀ i : Fin m, i ≠ j → e i = Edit.K := by
      intro i hi
      by_contra hne
      have hi_mem : i ∈ Finset.univ.filter (fun i : Fin m => e i ≠ Edit.K) := by
        simp [hne]
      rw [hj, Finset.mem_singleton] at hi_mem
      exact hi hi_mem
    cases hej : e j with
    | K => exact absurd hej hj_mem
    | D =>
      left; refine ⟨j, funext fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [singleDel, hej]
      · simp [singleDel, hij, hother i hij]
    | I =>
      right; refine ⟨j, funext fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [singleIns, hej]
      · simp [singleIns, hij, hother i hij]
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact singleDel_editCount j
    · exact singleIns_editCount j

private lemma idsOutList_singleDel {m : ℕ} (x : Fin m → Bool) (j : Fin m)
    (r : Fin m → Bool × Bool) :
    idsOutList (List.ofFn x) (List.ofFn (singleDel j)) (List.ofFn r) = delOutList x j := by
  unfold delOutList
  have h1 : ∀ (k : ℕ) (x : Fin k → Bool) (e : Fin k → Edit) (r1 r2 : Fin k → Bool × Bool),
      (∀ i, e i ≠ Edit.I) →
      idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r1) =
      idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r2) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; simp [idsOutList]
    | succ k ih =>
      intro x e r1 r2 h
      simp only [List.ofFn_succ, idsOutList]
      congr 1
      · have h0 := h 0
        cases he : e 0 with
        | K => rfl
        | D => rfl
        | I => exact absurd he h0
      · exact ih _ _ _ _ (fun i => h i.succ)
  have hupd : singleDel j = Function.update (fun _ => Edit.K) j Edit.D := by
    funext i; by_cases hij : i = j <;> simp [singleDel, hij]
  rw [hupd]
  exact h1 m x _ r (fun _ => (false, false)) (fun i => by
    by_cases hij : i = j <;> simp [hij])

private lemma idsOutList_singleIns {m : ℕ} (x : Fin m → Bool) (j : Fin m)
    (r : Fin m → Bool × Bool) :
    idsOutList (List.ofFn x) (List.ofFn (singleIns j)) (List.ofFn r) =
      insOutList x j (r j).1 (r j).2 := by
  unfold insOutList
  have h1 : ∀ (k : ℕ) (x : Fin k → Bool) (e : Fin k → Edit) (r1 r2 : Fin k → Bool × Bool),
      (∀ i, e i = Edit.I → r1 i = r2 i) →
      idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r1) =
      idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r2) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; simp [idsOutList]
    | succ k ih =>
      intro x e r1 r2 h
      simp only [List.ofFn_succ, idsOutList]
      congr 1
      · cases he : e 0 with
        | K => rfl
        | D => rfl
        | I => simp [editOut, h 0 he]
      · exact ih _ _ _ _ (fun i hi => h i.succ hi)
  have hupd : singleIns j = Function.update (fun _ => Edit.K) j Edit.I := by
    funext i; by_cases hij : i = j <;> simp [singleIns, hij]
  rw [hupd]
  exact h1 m x _ r (fun _ => ((r j).1, (r j).2)) (fun i hi => by
    by_cases hij : i = j
    · subst hij; exact Prod.mk.eta.symm
    · simp [hij] at hi)

private lemma insOutList_injective_pair {m : ℕ} (x : Fin m → Bool) (j : Fin m)
    {b1 b2 b1' b2' : Bool}
    (h : insOutList x j b1 b2 = insOutList x j b1' b2') :
    b1 = b1' ∧ b2 = b2' := by
  have h1 := congrArg (fun l => l[j.1]?) h
  have h2 := congrArg (fun l => l[j.1 + 1]?) h
  rw [insOutList_eq_append, insOutList_eq_append] at h1 h2
  have htake : ((List.ofFn x).take j.1).length = j.1 := by
    rw [List.length_take, List.length_ofFn]; omega
  have hg : ∀ (c1 c2 : Bool),
      ((List.ofFn x).take j.1 ++ [c1, c2] ++ (List.ofFn x).drop (j.1 + 1))[j.1]? = some c1 ∧
      ((List.ofFn x).take j.1 ++ [c1, c2] ++ (List.ofFn x).drop (j.1 + 1))[j.1 + 1]? = some c2 := by
    intro c1 c2
    constructor
    · rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp [htake]
    · rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp [htake]
  rw [(hg b1 b2).1, (hg b1' b2').1, Option.some.injEq] at h1
  rw [(hg b1 b2).2, (hg b1' b2').2, Option.some.injEq] at h2
  exact ⟨h1, h2⟩

private lemma editProdProb_singleDel (pd pi : ℝ) {m : ℕ} (j : Fin m) :
    (∏ i : Fin m, editProb1 pd pi (singleDel j i)) = pd * (1 - pd - pi) ^ (m - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj : editProb1 pd pi (singleDel j j) = pd := by simp [singleDel, editProb1]
  have hrest : ∏ i ∈ Finset.univ.erase j, editProb1 pd pi (singleDel j i) =
      (1 - pd - pi) ^ (m - 1) := by
    have hconst : ∀ i ∈ Finset.univ.erase j, editProb1 pd pi (singleDel j i) = 1 - pd - pi := by
      intro i hi
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      simp [singleDel, hne, editProb1]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin]
  rw [hj, hrest]

private lemma editProdProb_singleIns (pd pi : ℝ) {m : ℕ} (j : Fin m) :
    (∏ i : Fin m, editProb1 pd pi (singleIns j i)) = pi * (1 - pd - pi) ^ (m - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj : editProb1 pd pi (singleIns j j) = pi := by simp [singleIns, editProb1]
  have hrest : ∏ i ∈ Finset.univ.erase j, editProb1 pd pi (singleIns j i) =
      (1 - pd - pi) ^ (m - 1) := by
    have hconst : ∀ i ∈ Finset.univ.erase j, editProb1 pd pi (singleIns j i) = 1 - pd - pi := by
      intro i hi
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      simp [singleIns, hne, editProb1]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin]
  rw [hj, hrest]

private def listToOut {m : ℕ} (l : List Bool) (hl : l.length ≤ 2 * m) : OutType m :=
  ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i => l.get ⟨i.1, i.2⟩⟩

private lemma listToOut_toList {m : ℕ} (l : List Bool) (hl : l.length ≤ 2 * m) :
    List.ofFn (listToOut l hl).2 = l := by
  apply List.ext_getElem
  · simp [listToOut]
  · intro i h1 h2; simp [listToOut]

/-- **Single-block lower bound at uniform input:**
`m * (p_d + p_i) * (1 - p_d - p_i)^(m - 1) * c_n m ≤ H_{U_m}(E^m | X^m, Y)`. -/
theorem condEditEntropy_uniform_single_block_ge
    (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (m : ℕ) (hm : 0 < m) :
    (m : ℝ) * (pd + pi) * (1 - (pd + pi)) ^ (m - 1) * c_n m ≤
      condEditEntropy pd pi hpd hpi hp m ProbDist.uniform := by
  let g : (Fin m → Edit) → Option (Fin m → Edit) :=
    fun e => if (Finset.univ.filter (fun i : Fin m => e i ≠ Edit.K)).card = 1 then none else some e
  let Q := (idsJointDist pd pi hpd hpi hp m ProbDist.uniform).map
    (fun t => (t.2.1, ((t.1, idsOut t.1 t.2.1 t.2.2), g t.2.1)))
  have hQ_le : condEntropy Q ≤ condEditEntropy pd pi hpd hpi hp m ProbDist.uniform := by
    have h1 := condEntropy_le_map_right Q Prod.fst
    have hmap : Q.map (Prod.map id Prod.fst) =
        (idsJointDist pd pi hpd hpi hp m ProbDist.uniform).map
          (fun t => (t.2.1, (t.1, idsOut t.1 t.2.1 t.2.2))) := by
      dsimp only [Q]
      rw [probDist_map_comp']
      rfl
    rw [hmap] at h1
    exact h1
  let qDel : ℝ := (1 / (2 : ℝ) ^ m) * (pd * (1 - pd - pi) ^ (m - 1))
  let qIns : ℝ := (1 / (2 : ℝ) ^ m) * (pi * (1 - pd - pi) ^ (m - 1)) * (1 / 4 : ℝ)
  have hQ_del : ∀ (x : Fin m → Bool) (j : Fin m) (y : OutType m),
      Q.pmf (singleDel j, ((x, y), none)) = if List.ofFn y.2 = delOutList x j then qDel else 0 := by
    intro x j y
    unfold Q ProbDist.map
    dsimp only
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (singleDel j)]
      · have hg : g (singleDel j) = none := by simp [g, singleDel_editCount]
        have hout : ∀ r : Fin m → Bool × Bool,
            List.ofFn (idsOut x (singleDel j) r).2 = delOutList x j := fun r => by
          rw [idsOut_toList]; exact idsOutList_singleDel x j r
        by_cases hy : List.ofFn y.2 = delOutList x j
        · rw [if_pos hy]
          have hcond : ∀ r : Fin m → Bool × Bool,
              (singleDel j, ((x, idsOut x (singleDel j) r), g (singleDel j))) =
              (singleDel j, ((x, y), none)) := by
            intro r
            simp only [hg, Prod.mk.injEq, true_and, and_true]
            exact outType_ext_list ((hout r).trans hy.symm)
          simp_rw [hcond]
          simp only [↓reduceIte]
          unfold idsJointDist ProbDist.prod editDist iidDist editDist1 replDist ProbDist.uniform
          dsimp only
          simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
          rw [editProdProb_singleDel]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
          dsimp only [qDel]
          have h4ne : ((4 : ℝ) ^ m) ≠ 0 := by positivity
          push_cast
          field_simp
        · rw [if_neg hy]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [if_neg]
          intro h
          have hy' : idsOut x (singleDel j) r = y :=
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).2
          exact hy ((congrArg (fun o : OutType m => List.ofFn o.2) hy').symm.trans (hout r))
      · intro e _ he
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [he]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun er _ => ?_
      simp [hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_ins : ∀ (x : Fin m → Bool) (j : Fin m) (y : OutType m),
      Q.pmf (singleIns j, ((x, y), none)) =
        if ∃ b1 b2 : Bool, List.ofFn y.2 = insOutList x j b1 b2 then qIns else 0 := by
    intro x j y
    unfold Q ProbDist.map
    dsimp only
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (singleIns j)]
      · have hg : g (singleIns j) = none := by simp [g, singleIns_editCount]
        have hout : ∀ r : Fin m → Bool × Bool,
            List.ofFn (idsOut x (singleIns j) r).2 = insOutList x j (r j).1 (r j).2 := fun r => by
          rw [idsOut_toList]; exact idsOutList_singleIns x j r
        by_cases hy : ∃ b1 b2 : Bool, List.ofFn y.2 = insOutList x j b1 b2
        · rw [if_pos hy]
          obtain ⟨b1, b2, hy_eq⟩ := hy
          have hiff : ∀ r : Fin m → Bool × Bool,
              ((singleIns j, ((x, idsOut x (singleIns j) r), g (singleIns j))) =
                (singleIns j, ((x, y), none))) ↔ r j = (b1, b2) := by
            intro r
            simp only [hg, Prod.mk.injEq, true_and, and_true]
            constructor
            · intro h
              have h1 : insOutList x j (r j).1 (r j).2 = insOutList x j b1 b2 :=
                (hout r).symm.trans ((congrArg (fun o : OutType m => List.ofFn o.2) h).trans hy_eq)
              obtain ⟨hb1, hb2⟩ := insOutList_injective_pair x j h1
              exact Prod.ext hb1 hb2
            · intro hr
              apply outType_ext_list
              rw [hout r, hr, hy_eq]
          simp_rw [hiff]
          unfold idsJointDist ProbDist.prod editDist iidDist editDist1 replDist ProbDist.uniform
          dsimp only
          simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
          rw [editProdProb_singleIns]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun r : Fin m → Bool × Bool => r j = (b1, b2))).card =
              4 ^ (m - 1) := by
            let e_sub : { r : Fin m → Bool × Bool // r j = (b1, b2) } ≃
                ({ i : Fin m // i ≠ j } → Bool × Bool) :=
              { toFun := fun r i => r.1 i.1
                invFun := fun f => ⟨fun i => if hi : i = j then (b1, b2) else f ⟨i, hi⟩,
                  by simp⟩
                left_inv := fun ⟨r, hr⟩ => Subtype.ext (funext fun i => by
                  by_cases hi : i = j
                  · subst hi; simp [hr]
                  · simp [hi])
                right_inv := fun f => funext fun ⟨i, hi⟩ => by simp [hi] }
            rw [← Fintype.card_subtype, Fintype.card_congr e_sub, Fintype.card_fun,
              Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl,
              Fintype.card_subtype_eq, Fintype.card_fin]
          rw [hcard]
          dsimp only [qIns]
          have h4pow : (4 : ℝ) ^ m = 4 * (4 : ℝ) ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm]
            rw [pow_succ, mul_comm]
          have h4ne : ((4 : ℝ) ^ (m - 1)) ≠ 0 := by positivity
          push_cast
          rw [h4pow]
          field_simp
        · rw [if_neg hy]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [if_neg]
          intro h
          have hy' : List.ofFn y.2 = insOutList x j (r j).1 (r j).2 :=
            (congrArg (fun o : OutType m => List.ofFn o.2)
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).2).symm.trans (hout r)
          exact hy ⟨(r j).1, (r j).2, hy'⟩
      · intro e _ he
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [he]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun er _ => ?_
      simp [hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_snd_none : ∀ (x : Fin m → Bool) (y : OutType m),
      Q.snd.pmf ((x, y), none) =
        (∑ k : Fin m, Q.pmf (singleDel k, ((x, y), none))) +
        (∑ k : Fin m, Q.pmf (singleIns k, ((x, y), none))) := by
    intro x y
    unfold ProbDist.snd
    have hzero : ∀ e : Fin m → Edit,
        e ∉ (Finset.univ.image (@singleDel m) ∪ Finset.univ.image (@singleIns m)) →
        Q.pmf (e, ((x, y), none)) = 0 := by
      intro e he
      unfold Q ProbDist.map
      dsimp only
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg]
      intro h
      have hge : g e = none := by
        have h1 : t.2.1 = e := (Prod.mk.inj h).1
        have h2 : g t.2.1 = none := (Prod.mk.inj (Prod.mk.inj h).2).2
        rwa [h1] at h2
      have hcnt : (Finset.univ.filter (fun i : Fin m => e i ≠ Edit.K)).card = 1 := by
        dsimp only [g] at hge
        by_contra hne
        rw [if_neg hne] at hge
        cases hge
      rw [editCount_one_iff] at hcnt
      apply he
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases hcnt with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; exact ⟨k, Finset.mem_univ k, rfl⟩
      · right; exact ⟨k, Finset.mem_univ k, rfl⟩
    change ∑ e ∈ Finset.univ, Q.pmf (e, ((x, y), none)) = _
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun e _ he => hzero e he)]
    have hdisj : Disjoint (Finset.univ.image (@singleDel m)) (Finset.univ.image (@singleIns m)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨k1, _, rfl⟩
      rcases h2 with ⟨k2, _, h⟩
      exact singleDel_ne_singleIns k1 k2 h.symm
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => singleDel_injective h),
      Finset.sum_image (fun a _ b _ h => singleIns_injective h)]
  have hQ_snd_del : ∀ (x : Fin m → Bool) (j : Fin m),
      Q.snd.pmf ((x, listToOut (delOutList x j) (by rw [delOutList_length]; omega)), none) =
        (M_D m x j : ℝ) * qDel := by
    intro x j
    rw [hQ_snd_none]
    have hins0 : ∑ k : Fin m, Q.pmf (singleIns k, ((x, listToOut (delOutList x j) (by rw [delOutList_length]; omega)), none)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hQ_ins, listToOut_toList, if_neg]
      rintro ⟨b1, b2, h⟩
      have hlen := congrArg List.length h
      rw [delOutList_length, insOutList_length] at hlen
      omega
    rw [hins0, add_zero]
    simp_rw [hQ_del, listToOut_toList]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (by
      unfold M_D delCompat
      congr 1; ext k; simp [eq_comm])
  have hQ_snd_ins : ∀ (x : Fin m → Bool) (j : Fin m) (b1 b2 : Bool),
      Q.snd.pmf ((x, listToOut (insOutList x j b1 b2) (by rw [insOutList_length]; omega)), none) =
        (M_I m x j b1 b2 : ℝ) * qIns := by
    intro x j b1 b2
    rw [hQ_snd_none]
    have hdel0 : ∑ k : Fin m, Q.pmf (singleDel k, ((x, listToOut (insOutList x j b1 b2) (by rw [insOutList_length]; omega)), none)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hQ_del, listToOut_toList, if_neg]
      intro h
      have hlen := congrArg List.length h
      rw [delOutList_length, insOutList_length] at hlen
      omega
    rw [hdel0, zero_add]
    simp_rw [hQ_ins, listToOut_toList]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (by
      unfold M_I insCompat
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b1', b2', h⟩; exact ⟨b1', b2', h.symm⟩
      · rintro ⟨b1', b2', h⟩; exact ⟨b1', b2', h.symm⟩)
  let fDel : (Fin m → Bool) × Fin m →
      (Fin m → Edit) × (((Fin m → Bool) × OutType m) × Option (Fin m → Edit)) :=
    fun p => (singleDel p.2, ((p.1, listToOut (delOutList p.1 p.2) (by rw [delOutList_length]; omega)), none))
  let fIns : (Fin m → Bool) × Fin m × Bool × Bool →
      (Fin m → Edit) × (((Fin m → Bool) × OutType m) × Option (Fin m → Edit)) :=
    fun p => (singleIns p.2.1,
      ((p.1, listToOut (insOutList p.1 p.2.1 p.2.2.1 p.2.2.2) (by rw [insOutList_length]; omega)), none))
  have hfDel_inj : Function.Injective fDel := by
    intro ⟨x1, j1⟩ ⟨x2, j2⟩ h
    simp only [fDel, Prod.mk.injEq] at h
    exact Prod.ext h.2.1.1 (singleDel_injective h.1)
  have hfIns_inj : Function.Injective fIns := by
    intro ⟨x1, j1, b1, b2⟩ ⟨x2, j2, b1', b2'⟩ h
    simp only [fIns, Prod.mk.injEq] at h
    have hx : x1 = x2 := h.2.1.1
    have hj : j1 = j2 := singleIns_injective h.1
    subst hx; subst hj
    have hy : insOutList x1 j1 b1 b2 = insOutList x1 j1 b1' b2' := by
      have := congrArg (fun o : OutType m => List.ofFn o.2) h.2.1.2
      rwa [listToOut_toList, listToOut_toList] at this
    obtain ⟨hb1, hb2⟩ := insOutList_injective_pair x1 j1 hy
    subst hb1; subst hb2; rfl
  have hdisj_img : Disjoint (Finset.univ.image fDel) (Finset.univ.image fIns) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨p1, _, rfl⟩
    rcases h2 with ⟨p2, _, h⟩
    exact singleDel_ne_singleIns p1.2 p2.2.1 (congrArg Prod.fst h).symm
  let term : (Fin m → Edit) × (((Fin m → Bool) × OutType m) × Option (Fin m → Edit)) → ℝ :=
    fun ab => if Q.pmf ab = 0 then 0 else Q.pmf ab * log2 (Q.snd.pmf ab.2 / Q.pmf ab)
  have hsum_le : (∑ z ∈ Finset.univ.image fDel, term z) + (∑ z ∈ Finset.univ.image fIns, term z) ≤
      condEntropy Q := by
    rw [condEntropy_eq_sum_log2_div, ← Finset.sum_union hdisj_img]
    exact Finset.sum_le_univ_sum_of_nonneg (fun ab => condEntropy_term_nonneg Q ab)
  have hDel_val : ∑ z ∈ Finset.univ.image fDel, term z =
      (m : ℝ) * pd * (1 - (pd + pi)) ^ (m - 1) * c_n m := by
    rw [Finset.sum_image (fun a _ b _ h => hfDel_inj h)]
    have hpt : ∀ p : (Fin m → Bool) × Fin m, term (fDel p) = qDel * Real.logb 2 (M_D m p.1 p.2 : ℝ) := by
      intro ⟨x, j⟩
      dsimp only [term, fDel]
      rw [hQ_del, listToOut_toList, if_pos rfl, hQ_snd_del]
      by_cases hq : qDel = 0
      · simp [hq]
      · simp only [hq, ↓reduceIte]
        rw [mul_div_cancel_right₀ _ hq]
        rfl
    simp_rw [hpt]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp only [c_n, Nat.ne_of_gt hm, ↓reduceIte]
    simp_rw [← Finset.mul_sum]
    dsimp only [qDel]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have h2_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    have hsub : 1 - pd - pi = 1 - (pd + pi) := by ring
    rw [hsub, one_div_pow]
    field_simp
  have hIns_val : ∑ z ∈ Finset.univ.image fIns, term z =
      (m : ℝ) * pi * (1 - (pd + pi)) ^ (m - 1) * c_n m := by
    rw [Finset.sum_image (fun a _ b _ h => hfIns_inj h)]
    have hpt : ∀ p : (Fin m → Bool) × Fin m × Bool × Bool,
        term (fIns p) = qIns * Real.logb 2 (M_I m p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ) := by
      intro ⟨x, j, b1, b2⟩
      have hp : Q.pmf (fIns (x, j, b1, b2)) = qIns := by
        dsimp only [fIns]
        rw [hQ_ins, listToOut_toList, if_pos ⟨b1, b2, rfl⟩]
      dsimp only [term]
      rw [hp]
      dsimp only [fIns]
      rw [hQ_snd_ins]
      by_cases hq : qIns = 0
      · simp [hq]
      · simp only [hq, ↓reduceIte]
        rw [mul_div_cancel_right₀ _ hq]
        rfl
    simp_rw [hpt]
    rw [c_n_eq_ins m hm]
    have hsum_eq : (∑ p : (Fin m → Bool) × Fin m × Bool × Bool,
        Real.logb 2 (M_I m p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =
        ∑ j : Fin m, ∑ q : (Fin m → Bool) × Bool × Bool,
          Real.logb 2 (M_I m q.1 j q.2.1 q.2.2 : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [← Finset.mul_sum, hsum_eq]
    simp_rw [← Finset.mul_sum]
    dsimp only [qIns]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have h2_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    have hsub : 1 - pd - pi = 1 - (pd + pi) := by ring
    have hpow2 : ((1 / 2 : ℝ) ^ (m + 2)) = (1 / (2 : ℝ) ^ m) * (1 / 4 : ℝ) := by
      rw [pow_add, one_div_pow]; norm_num
    rw [hsub, hpow2]
    field_simp
  have hcomb : (m : ℝ) * (pd + pi) * (1 - (pd + pi)) ^ (m - 1) * c_n m =
      (m : ℝ) * pd * (1 - (pd + pi)) ^ (m - 1) * c_n m +
      (m : ℝ) * pi * (1 - (pd + pi)) ^ (m - 1) * c_n m := by ring
  linarith

/-- **Block-partition lower bound at uniform input (for both Theorem 2 Step 2 & Theorem 3):**
For any `n, m` with `0 < m`,
`(n / m) * m * (p_d + p_i) * (1 - p_d - p_i)^(m - 1) * c_n m ≤ H_{U_n}(E^n | X^n, Y)`. -/
theorem condEditEntropy_uniform_block_ge
    (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n m : ℕ) (hm : 0 < m) :
    ((n / m : ℕ) : ℝ) * ((m : ℝ) * (pd + pi) * (1 - (pd + pi)) ^ (m - 1) * c_n m) ≤
      condEditEntropy pd pi hpd hpi hp n ProbDist.uniform := by
  have h1 := condEditEntropy_uniform_single_block_ge pd pi hpd hpi hp m hm
  have h2 := condEditEntropy_uniform_mul_le pd pi hpd hpi hp (n / m) m
  have h3 := condEditEntropy_uniform_mono pd pi hpd hpi hp (Nat.div_mul_le_self n m)
  have hmul : ((n / m : ℕ) : ℝ) * ((m : ℝ) * (pd + pi) * (1 - (pd + pi)) ^ (m - 1) * c_n m) ≤
      ((n / m : ℕ) : ℝ) * condEditEntropy pd pi hpd hpi hp m ProbDist.uniform :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
