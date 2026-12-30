import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.FiveInterval

/-!
# Five-Interval Exact Mutual Information Formula and Lower Bound

Using `shortBlockEffDMC_prod_eq`, proves the exact five-interval formula for `shortJ_S`
under temporally independent product laws `P₁ = prodBlockDist p`, `P₂ = prodBlockDist q`:
- `five_interval_exact_le` (`e₁ ≤ e₂`, `s = e₂ - e₁`):
  `shortJ_S W hd (prodBlockDist p) (prodBlockDist q) S e₁ e₂ he₁ he₂ =`
  `  ∑ k : Fin m, macF_S W S (p k) (q ⟨(k.val + m - (e₂ - e₁)) % m, _⟩) -`
  `  ∑ k : Fin (e₂ - e₁), macCondDep W (p ⟨k.val, _⟩) (q ⟨m - (e₂ - e₁) + k.val, _⟩)`.
- `five_interval_lower_bound` (for all `e₁, e₂ ≤ d_m`):
  `∑ k : Fin m, macF_S W S (p k) (q ⟨(k.val + m + e₁ - e₂) % m, _⟩) - (Int.natAbs (e₁ - e₂) : ℝ) * condDepParam W ≤`
  `  shortJ_S W hd (prodBlockDist p) (prodBlockDist q) S e₁ e₂ he₁ he₂`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Helper: entropy of a finite product distribution over a `Fintype ι` (generalizing `shannonEntropy_piProdDist`). -/
lemma shannonEntropy_fintype_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [Fintype X]
    (P : ι → ProbDist X) :
    shannonEntropy
      ({ pmf := fun z => ∏ i : ι, (P i).pmf (z i)
         nonneg := fun z => Finset.prod_nonneg fun i _ => (P i).nonneg (z i)
         sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => (P i).sum_one } :
        ProbDist (ι → X)) =
    ∑ i : ι, shannonEntropy (P i) := by
  let e := Fintype.equivFin ι
  let ePi : (ι → X) ≃ (Fin (Fintype.card ι) → X) :=
    { toFun := fun f j => f (e.symm j)
      invFun := fun g i => g (e i)
      left_inv := fun f => by funext i; dsimp only; rw [e.symm_apply_apply]
      right_inv := fun g => by funext j; dsimp only; rw [e.apply_symm_apply] }
  have hmap : ({ pmf := fun z => ∏ i : ι, (P i).pmf (z i)
                 nonneg := fun z => Finset.prod_nonneg fun i _ => (P i).nonneg (z i)
                 sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => (P i).sum_one } :
                ProbDist (ι → X)).map ePi =
      piProdDist (fun j : Fin (Fintype.card ι) => P (e.symm j)) := by
    classical
    unfold ProbDist.map piProdDist
    congr; funext g; dsimp only
    rw [Finset.sum_eq_single (ePi.symm g)]
    · rw [if_pos (ePi.apply_symm_apply g)]
      rw [← Fintype.prod_equiv e.symm (fun j => (P (e.symm j)).pmf (ePi.symm g (e.symm j)))
        (fun i => (P i).pmf (ePi.symm g i)) (fun _ => rfl)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have h : ePi.symm g (e.symm j) = g j := congrFun (ePi.apply_symm_apply g) j
      rw [h]
    · intro f _ hne; split_ifs with h
      · exfalso; apply hne; exact (Equiv.eq_symm_apply ePi).mpr h
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← shannonEntropy_map_equiv ePi, hmap, shannonEntropy_piProdDist]
  exact Fintype.sum_equiv e.symm (fun j => shannonEntropy (P (e.symm j))) (fun i => shannonEntropy (P i))
    (fun _ => rfl)

private lemma probDist_pi_map {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Type*} [Fintype A] [Fintype B]
    (P : ι → ProbDist A) (g : A → B) :
    ({ pmf := fun f => ∏ i, (P i).pmf (f i)
       nonneg := fun f => Finset.prod_nonneg fun i _ => (P i).nonneg _
       sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => (P i).sum_one } :
      ProbDist (ι → A)).map (fun f i => g (f i)) =
    { pmf := fun f => ∏ i, ((P i).map g).pmf (f i)
      nonneg := fun f => Finset.prod_nonneg fun i _ => ((P i).map g).nonneg _
      sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => ((P i).map g).sum_one } := by
  classical
  unfold ProbDist.map; congr; funext h; dsimp only
  rw [Fintype.prod_sum (fun i a => if g a = h i then (P i).pmf a else 0)]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases heq : (fun i => g (f i)) = h
  · rw [if_pos heq]
    refine Finset.prod_congr rfl fun i _ => by rw [if_pos (congrFun heq i)]
  · rw [if_neg heq]
    have hex : ∃ i, g (f i) ≠ h i := by by_contra hall; push_neg at hall; exact heq (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- Helper: product of `ProbDist.prod` over a 4-tuple has additive entropy. -/
private lemma shannonEntropy_prod4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (PA : ProbDist A) (PB : ProbDist B) (PC : ProbDist C) (PD : ProbDist D) :
    shannonEntropy (PA.prod (PB.prod (PC.prod PD))) =
      shannonEntropy PA + shannonEntropy PB + shannonEntropy PC + shannonEntropy PD := by
  rw [shannonEntropy_prod, shannonEntropy_prod, shannonEntropy_prod]; ring

private lemma map_id_eq {A : Type*} [Fintype A] (P : ProbDist A) : P.map id = P := by
  classical
  unfold ProbDist.map; congr; funext x; simp

private lemma probDist_prod5_map {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype A₃] [Fintype A₄] [Fintype A₅]
    [Fintype B₁] [Fintype B₂] [Fintype B₃] [Fintype B₄] [Fintype B₅]
    (P₁ : ProbDist A₁) (P₂ : ProbDist A₂) (P₃ : ProbDist A₃) (P₄ : ProbDist A₄) (P₅ : ProbDist A₅)
    (f₁ : A₁ → B₁) (f₂ : A₂ → B₂) (f₃ : A₃ → B₃) (f₄ : A₄ → B₄) (f₅ : A₅ → B₅) :
    (P₁.prod (P₂.prod (P₃.prod (P₄.prod P₅)))).map
      (fun b => (f₁ b.1, f₂ b.2.1, f₃ b.2.2.1, f₄ b.2.2.2.1, f₅ b.2.2.2.2)) =
    (P₁.map f₁).prod ((P₂.map f₂).prod ((P₃.map f₃).prod ((P₄.map f₄).prod (P₅.map f₅)))) := by
  rw [probDist_prod_map_prod P₁ (P₂.prod (P₃.prod (P₄.prod P₅))) f₁ (fun b => (f₂ b.1, f₃ b.2.1, f₄ b.2.2.1, f₅ b.2.2.2)),
      probDist_prod_map_prod P₂ (P₃.prod (P₄.prod P₅)) f₂ (fun b => (f₃ b.1, f₄ b.2.1, f₅ b.2.2)),
      probDist_prod_map_prod P₃ (P₄.prod P₅) f₃ (fun b => (f₄ b.1, f₅ b.2)),
      probDist_prod_map_prod P₄ P₅ f₄ f₅]

set_option maxHeartbeats 600000 in
/-- Five-interval exact formula for `e₁ ≤ e₂`:
    `J_S(e₁, e₂) = ∑_{k < m} f_S(p_k, q_{(k + m - s) % m}) - ∑_{k < s} I(X₁; X₂ | Y)_{p_k × q_{m - s + k}}`. -/
theorem five_interval_exact_le (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (p : Fin m → ProbDist X₁) (q : Fin m → ProbDist X₂)
    (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) (hle : e₁ ≤ e₂) :
    let s := e₂ - e₁
    shortJ_S W hd (prodBlockDist p) (prodBlockDist q) S e₁ e₂ he₁ he₂ =
      (∑ k : Fin m, macF_S W S (p k) (q ⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩)) -
      (∑ k : Fin s, macCondDep W (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩)) := by
  classical
  intro s
  -- Define the 4 independent building-block distributions:
  -- 1. Overlapping triples on `Fin (m - s)`: `(U_{1, s+j}, U_{2, j}, Z_{e₂+j}) ~ W.joint (p_{s+j} × q_j)`
  let P_ov : ProbDist (Fin (m - s) → (X₁ × X₂) × Y) :=
    { pmf := fun f => ∏ j : Fin (m - s), (W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))).pmf (f j)
      nonneg := fun f => Finset.prod_nonneg fun j _ => (W.joint _).nonneg _
      sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun j _ => (W.joint _).sum_one }
  -- 2. Left crossing pairs on `Fin s`: `(U_{1, k}, Z_{e₁+k}) ~ (margDMC1 W q_{m-s+k}).joint p_k`
  let P_cr1 : ProbDist (Fin s → X₁ × Y) :=
    { pmf := fun f => ∏ k : Fin s, ((margDMC1 W (q ⟨m - s + k.val, by omega⟩)).joint (p ⟨k.val, by omega⟩)).pmf (f k)
      nonneg := fun f => Finset.prod_nonneg fun k _ => ((margDMC1 _ _).joint _).nonneg _
      sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun k _ => ((margDMC1 _ _).joint _).sum_one }
  -- 3. Right crossing pairs on `Fin s`: `(U_{2, m-s+k}, Z_{e₁+m+k}) ~ (margDMC2 W p_k).joint q_{m-s+k}`
  let P_cr2 : ProbDist (Fin s → X₂ × Y) :=
    { pmf := fun f => ∏ k : Fin s, ((margDMC2 W (p ⟨k.val, by omega⟩)).joint (q ⟨m - s + k.val, by omega⟩)).pmf (f k)
      nonneg := fun f => Finset.prod_nonneg fun k _ => ((margDMC2 _ _).joint _).nonneg _
      sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun k _ => ((margDMC2 _ _).joint _).sum_one }
  -- 4. Pure-noise outputs on `Fin e₁ × Fin (d_m - e₂)`
  let P_n1 : ProbDist (Fin e₁ → Y) :=
    { pmf := fun f => ∏ i : Fin e₁, (noiseDist W (p ⟨m - e₁ + i.val, by omega⟩) (q ⟨m - e₂ + i.val, by omega⟩)).pmf (f i)
      nonneg := fun f => Finset.prod_nonneg fun i _ => (noiseDist _ _ _).nonneg _
      sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => (noiseDist _ _ _).sum_one }
  let P_n2 : ProbDist (Fin (d_m - e₂) → Y) :=
    { pmf := fun f => ∏ i : Fin (d_m - e₂), (noiseDist W (p ⟨s + i.val, by omega⟩) (q ⟨i.val, by omega⟩)).pmf (f i)
      nonneg := fun f => Finset.prod_nonneg fun i _ => (noiseDist _ _ _).nonneg _
      sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => (noiseDist _ _ _).sum_one }
  let P_all := P_ov.prod (P_cr1.prod (P_cr2.prod (P_n1.prod P_n2)))
  -- Bijection between `((Fin m → X₁) × (Fin m → X₂)) × (Fin (m + d_m) → Y)` and the 5-block product!
  let toBlocks : ((Fin m → X₁) × (Fin m → X₂)) × (Fin (m + d_m) → Y) →
      (Fin (m - s) → (X₁ × X₂) × Y) × (Fin s → X₁ × Y) × (Fin s → X₂ × Y) × (Fin e₁ → Y) × (Fin (d_m - e₂) → Y) :=
    fun ⟨⟨u₁, u₂⟩, z⟩ =>
      (fun j => ((u₁ ⟨s + j.val, by omega⟩, u₂ ⟨j.val, by omega⟩), z ⟨e₂ + j.val, by omega⟩),
       fun k => (u₁ ⟨k.val, by omega⟩, z ⟨e₁ + k.val, by omega⟩),
       fun k => (u₂ ⟨m - s + k.val, by omega⟩, z ⟨e₁ + m + k.val, by omega⟩),
       fun i => z ⟨i.val, by omega⟩,
       fun i => z ⟨e₂ + m + i.val, by omega⟩)
  let fromBlocks :
      (Fin (m - s) → (X₁ × X₂) × Y) × (Fin s → X₁ × Y) × (Fin s → X₂ × Y) × (Fin e₁ → Y) × (Fin (d_m - e₂) → Y) →
      ((Fin m → X₁) × (Fin m → X₂)) × (Fin (m + d_m) → Y) :=
    fun ⟨ov, cr1, cr2, n1, n2⟩ =>
      ((fun k => if h : k.val < s then (cr1 ⟨k.val, h⟩).1 else (ov ⟨k.val - s, by omega⟩).1.1,
        fun k => if h : k.val < m - s then (ov ⟨k.val, h⟩).1.2 else (cr2 ⟨k.val - (m - s), by omega⟩).1),
       fun t =>
        if h1 : t.val < e₁ then n1 ⟨t.val, h1⟩
        else if h2 : t.val < e₂ then (cr1 ⟨t.val - e₁, by omega⟩).2
        else if h3 : t.val < e₁ + m then (ov ⟨t.val - e₂, by omega⟩).2
        else if h4 : t.val < e₂ + m then (cr2 ⟨t.val - e₁ - m, by omega⟩).2
        else n2 ⟨t.val - e₂ - m, by omega⟩)
  let eAll : (((Fin m → X₁) × (Fin m → X₂)) × (Fin (m + d_m) → Y)) ≃
      (Fin (m - s) → (X₁ × X₂) × Y) × (Fin s → X₁ × Y) × (Fin s → X₂ × Y) × (Fin e₁ → Y) × (Fin (d_m - e₂) → Y) :=
    { toFun := toBlocks
      invFun := fromBlocks
      left_inv := fun ⟨⟨u₁, u₂⟩, z⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext k; dsimp only [fromBlocks, toBlocks]
          by_cases h : k.val < s
          · rw [dif_pos h]
          · rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega
        · funext k; dsimp only [fromBlocks, toBlocks]
          by_cases h : k.val < m - s
          · rw [dif_pos h]
          · rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega
        · funext t; dsimp only [fromBlocks, toBlocks]
          by_cases h1 : t.val < e₁
          · rw [dif_pos h1]
          · rw [dif_neg h1]; by_cases h2 : t.val < e₂
            · rw [dif_pos h2]; congr 1; apply Fin.ext; dsimp only; omega
            · rw [dif_neg h2]; by_cases h3 : t.val < e₁ + m
              · rw [dif_pos h3]; congr 1; apply Fin.ext; dsimp only; omega
              · rw [dif_neg h3]; by_cases h4 : t.val < e₂ + m
                · rw [dif_pos h4]; congr 1; apply Fin.ext; dsimp only; omega
                · rw [dif_neg h4]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨ov, cr1, cr2, n1, n2⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
        · funext j; dsimp only [toBlocks, fromBlocks]
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          have h1 : (⟨s + j.val - s, by omega⟩ : Fin (m - s)) = j := Fin.ext (by dsimp; omega)
          have h2 : (⟨e₂ + j.val - e₂, by omega⟩ : Fin (m - s)) = j := Fin.ext (by dsimp; omega)
          rw [h1, h2]
        · funext k; dsimp only [toBlocks, fromBlocks]
          rw [dif_pos k.isLt, dif_neg (by omega), dif_pos (by omega)]
          have h1 : (⟨e₁ + k.val - e₁, by omega⟩ : Fin s) = k := Fin.ext (by dsimp; omega)
          rw [h1]
        · funext k; dsimp only [toBlocks, fromBlocks]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          have h1 : (⟨m - s + k.val - (m - s), by omega⟩ : Fin s) = k := Fin.ext (by dsimp; omega)
          have h2 : (⟨e₁ + m + k.val - e₁ - m, by omega⟩ : Fin s) = k := Fin.ext (by dsimp; omega)
          rw [h1, h2]
        · funext i; dsimp only [toBlocks, fromBlocks]; rw [dif_pos i.isLt]
        · funext i; dsimp only [toBlocks, fromBlocks]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have h1 : (⟨e₂ + m + i.val - e₂ - m, by omega⟩ : Fin (d_m - e₂)) = i := Fin.ext (by dsimp; omega)
          rw [h1] }
  -- Verify that `((shortBlockJoint ...).map (u₁, u₂, z) ↦ ((u₁, u₂), z)).map eAll = P_all`!
  let J := shortBlockJoint W hd (prodBlockDist p) (prodBlockDist q) e₁ e₂ he₁ he₂
  let Jpair := J.map (fun t => ((t.1, t.2.1), t.2.2))
  have hJpair_pmf : ∀ u₁ u₂ z, Jpair.pmf ((u₁, u₂), z) = P_all.pmf (eAll ((u₁, u₂), z)) := by
    intro u₁ u₂ z
    have heff := shortBlockJoint_eq_effDMC W hd (prodBlockDist p) (prodBlockDist q) e₁ e₂ he₁ he₂
    change (J.map (fun t => ((t.1, t.2.1), t.2.2))).pmf ((u₁, u₂), z) = _
    rw [heff]
    unfold DMC.joint ProbDist.prod
    dsimp only
    rw [shortBlockEffDMC_prod_eq W hd p q e₁ e₂ he₁ he₂ hle u₁ u₂ z]
    -- Split `∏ k : Fin m` for `p` into `[0, s)` and `[s, m)`, for `q` into `[0, m-s)` and `[m-s, m)`,
    -- and `∏ t : Fin (m + d_m)` into the 5 intervals `[0, e₁), [e₁, e₂), [e₂, e₁+m), [e₁+m, e₂+m), [e₂+m, m+d_m)`!
    have hp_split : (∏ k : Fin m, (p k).pmf (u₁ k)) =
        (∏ k : Fin s, (p ⟨k.val, by omega⟩).pmf (u₁ ⟨k.val, by omega⟩)) *
        (∏ j : Fin (m - s), (p ⟨s + j.val, by omega⟩).pmf (u₁ ⟨s + j.val, by omega⟩)) := by
      have hm : m = s + (m - s) := by omega
      let ep : Fin m ≃ Fin s ⊕ Fin (m - s) :=
        { toFun := fun k => if h : k.val < s then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - s, by omega⟩
          invFun := fun x => match x with | Sum.inl k => ⟨k.val, by omega⟩ | Sum.inr j => ⟨s + j.val, by omega⟩
          left_inv := fun k => by
            by_cases h : k.val < s <;> simp [h] <;> apply Fin.ext <;> dsimp <;> omega
          right_inv := fun x => by cases x with
            | inl k => simp [k.isLt]
            | inr j => simp [show ¬ s + j.val < s by omega] }
      let g : Fin s ⊕ Fin (m - s) → ℝ := fun x => match x with
        | Sum.inl k => (p ⟨k.val, by omega⟩).pmf (u₁ ⟨k.val, by omega⟩)
        | Sum.inr j => (p ⟨s + j.val, by omega⟩).pmf (u₁ ⟨s + j.val, by omega⟩)
      refine (Fintype.prod_equiv ep _ g fun k => ?_).trans (Fintype.prod_sum_type g)
      dsimp only [ep, Equiv.coe_fn_mk, g]; by_cases h : k.val < s
      · rw [dif_pos h]
      · rw [dif_neg h]
        have hidx : (⟨s + (k.val - s), by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
        simp only [hidx]
    have hq_split : (∏ k : Fin m, (q k).pmf (u₂ k)) =
        (∏ j : Fin (m - s), (q ⟨j.val, by omega⟩).pmf (u₂ ⟨j.val, by omega⟩)) *
        (∏ k : Fin s, (q ⟨m - s + k.val, by omega⟩).pmf (u₂ ⟨m - s + k.val, by omega⟩)) := by
      let eq_ : Fin m ≃ Fin (m - s) ⊕ Fin s :=
        { toFun := fun k => if h : k.val < m - s then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - (m - s), by omega⟩
          invFun := fun x => match x with | Sum.inl j => ⟨j.val, by omega⟩ | Sum.inr k => ⟨m - s + k.val, by omega⟩
          left_inv := fun k => by
            by_cases h : k.val < m - s <;> simp [h] <;> apply Fin.ext <;> dsimp <;> omega
          right_inv := fun x => by cases x with
            | inl j => simp [j.isLt]
            | inr k => simp [show ¬ m - s + k.val < m - s by omega] }
      let g : Fin (m - s) ⊕ Fin s → ℝ := fun x => match x with
        | Sum.inl j => (q ⟨j.val, by omega⟩).pmf (u₂ ⟨j.val, by omega⟩)
        | Sum.inr k => (q ⟨m - s + k.val, by omega⟩).pmf (u₂ ⟨m - s + k.val, by omega⟩)
      refine (Fintype.prod_equiv eq_ _ g fun k => ?_).trans (Fintype.prod_sum_type g)
      dsimp only [eq_, Equiv.coe_fn_mk, g]; by_cases h : k.val < m - s
      · rw [dif_pos h]
      · rw [dif_neg h]
        have hidx : (⟨m - s + (k.val - (m - s)), by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
        simp only [hidx]
    have hz_split : (∏ t : Fin (m + d_m), fiveIntervalCoordTrans W hd p q e₁ e₂ he₁ he₂ hle u₁ u₂ t (z t)) =
        (∏ i : Fin e₁, (noiseDist W (p ⟨m - e₁ + i.val, by omega⟩) (q ⟨m - e₂ + i.val, by omega⟩)).pmf (z ⟨i.val, by omega⟩)) *
        (∏ k : Fin s, (margDMC1 W (q ⟨m - s + k.val, by omega⟩)).trans (u₁ ⟨k.val, by omega⟩) (z ⟨e₁ + k.val, by omega⟩)) *
        (∏ j : Fin (m - s), W.trans (u₁ ⟨s + j.val, by omega⟩, u₂ ⟨j.val, by omega⟩) (z ⟨e₂ + j.val, by omega⟩)) *
        (∏ k : Fin s, (margDMC2 W (p ⟨k.val, by omega⟩)).trans (u₂ ⟨m - s + k.val, by omega⟩) (z ⟨e₁ + m + k.val, by omega⟩)) *
        (∏ i : Fin (d_m - e₂), (noiseDist W (p ⟨s + i.val, by omega⟩) (q ⟨i.val, by omega⟩)).pmf (z ⟨e₂ + m + i.val, by omega⟩)) := by
      -- Biject `Fin (m + d_m)` with `Fin e₁ ⊕ Fin s ⊕ Fin (m - s) ⊕ Fin s ⊕ Fin (d_m - e₂)`!
      let ez : Fin (m + d_m) ≃ Fin e₁ ⊕ (Fin s ⊕ (Fin (m - s) ⊕ (Fin s ⊕ Fin (d_m - e₂)))) :=
        { toFun := fun t =>
            if h1 : t.val < e₁ then Sum.inl ⟨t.val, h1⟩
            else if h2 : t.val < e₂ then Sum.inr (Sum.inl ⟨t.val - e₁, by omega⟩)
            else if h3 : t.val < e₁ + m then Sum.inr (Sum.inr (Sum.inl ⟨t.val - e₂, by omega⟩))
            else if h4 : t.val < e₂ + m then Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨t.val - e₁ - m, by omega⟩)))
            else Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨t.val - e₂ - m, by omega⟩)))
          invFun := fun x => match x with
            | Sum.inl i => ⟨i.val, by omega⟩
            | Sum.inr (Sum.inl k) => ⟨e₁ + k.val, by omega⟩
            | Sum.inr (Sum.inr (Sum.inl j)) => ⟨e₂ + j.val, by omega⟩
            | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => ⟨e₁ + m + k.val, by omega⟩
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => ⟨e₂ + m + i.val, by omega⟩
          left_inv := fun t => by
            apply Fin.ext; dsimp only
            by_cases h1 : t.val < e₁
            · simp [h1]
            · by_cases h2 : t.val < e₂
              · simp [h1, h2]; omega
              · by_cases h3 : t.val < e₁ + m
                · simp [h1, h2, h3]; omega
                · by_cases h4 : t.val < e₂ + m
                  · simp [h1, h2, h3, h4]; omega
                  · simp [h1, h2, h3, h4]; omega
          right_inv := fun x => by
            rcases x with i | (k | (j | (k | i)))
            · simp [i.isLt]
            · simp [show ¬ e₁ + k.val < e₁ by omega, show e₁ + k.val < e₂ by have := k.isLt; omega]
            · simp [show ¬ e₂ + j.val < e₁ by omega, show ¬ e₂ + j.val < e₂ by omega,
                show e₂ + j.val < e₁ + m by have := j.isLt; omega]
            · simp [show ¬ e₁ + m + k.val < e₁ by omega, show ¬ e₁ + m + k.val < e₂ by omega,
                show ¬ e₁ + m + k.val < e₁ + m by omega, show e₁ + m + k.val < e₂ + m by have := k.isLt; omega]
              apply Fin.ext; dsimp; omega
            · simp [show ¬ e₂ + m + i.val < e₁ by omega, show ¬ e₂ + m + i.val < e₂ by omega,
                show ¬ e₂ + m + i.val < e₁ + m by omega, show ¬ e₂ + m + i.val < e₂ + m by omega]
              apply Fin.ext; dsimp; omega }
      rw [Fintype.prod_equiv ez _ (fun x => fiveIntervalCoordTrans W hd p q e₁ e₂ he₁ he₂ hle u₁ u₂ (ez.symm x) (z (ez.symm x)))
        (fun t => by rw [ez.symm_apply_apply])]
      simp only [Fintype.prod_sum_type]
      -- Match each of the 5 interval factors
      have hf1 : ∀ i : Fin e₁, fiveIntervalCoordTrans W hd p q e₁ e₂ he₁ he₂ hle u₁ u₂ (ez.symm (Sum.inl i)) (z (ez.symm (Sum.inl i))) =
          (noiseDist W (p ⟨m - e₁ + i.val, by omega⟩) (q ⟨m - e₂ + i.val, by omega⟩)).pmf (z ⟨i.val, by omega⟩) := fun i => by
        unfold fiveIntervalCoordTrans; dsimp only [ez, Equiv.coe_fn_symm_mk]; rw [dif_pos i.isLt]
      have hf2 : ∀ k : Fin s, fiveIntervalCoordTrans W hd p q e₁ e₂ he₁ he₂ hle u₁ u₂ (ez.symm (Sum.inr (Sum.inl k))) (z (ez.symm (Sum.inr (Sum.inl k)))) =
          (margDMC1 W (q ⟨m - s + k.val, by omega⟩)).trans (u₁ ⟨k.val, by omega⟩) (z ⟨e₁ + k.val, by omega⟩) := fun k => by
        unfold fiveIntervalCoordTrans; dsimp only [ez, Equiv.coe_fn_symm_mk]
        rw [dif_neg (by omega), dif_pos (by have := k.isLt; omega)]
        have hidx1 : (⟨m - e₂ + (e₁ + k.val), by omega⟩ : Fin m) = ⟨m - s + k.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨e₁ + k.val - e₁, by omega⟩ : Fin m) = ⟨k.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]
      have hf3 : ∀ j : Fin (m - s), fiveIntervalCoordTrans W hd p q e₁ e₂ he₁ he₂ hle u₁ u₂ (ez.symm (Sum.inr (Sum.inr (Sum.inl j)))) (z (ez.symm (Sum.inr (Sum.inr (Sum.inl j))))) =
          W.trans (u₁ ⟨s + j.val, by omega⟩, u₂ ⟨j.val, by omega⟩) (z ⟨e₂ + j.val, by omega⟩) := fun j => by
        unfold fiveIntervalCoordTrans; dsimp only [ez, Equiv.coe_fn_symm_mk]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by have := j.isLt; omega)]
        have hidx1 : (⟨e₂ + j.val - e₁, by omega⟩ : Fin m) = ⟨s + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨e₂ + j.val - e₂, by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]
      have hf4 : ∀ k : Fin s, fiveIntervalCoordTrans W hd p q e₁ e₂ he₁ he₂ hle u₁ u₂ (ez.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) (z (ez.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))) =
          (margDMC2 W (p ⟨k.val, by omega⟩)).trans (u₂ ⟨m - s + k.val, by omega⟩) (z ⟨e₁ + m + k.val, by omega⟩) := fun k => by
        unfold fiveIntervalCoordTrans; dsimp only [ez, Equiv.coe_fn_symm_mk]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by have := k.isLt; omega)]
        have hidx1 : (⟨e₁ + m + k.val - e₁ - m, by omega⟩ : Fin m) = ⟨k.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨e₁ + m + k.val - e₂, by omega⟩ : Fin m) = ⟨m - s + k.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]
      have hf5 : ∀ i : Fin (d_m - e₂), fiveIntervalCoordTrans W hd p q e₁ e₂ he₁ he₂ hle u₁ u₂ (ez.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) (z (ez.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) =
          (noiseDist W (p ⟨s + i.val, by omega⟩) (q ⟨i.val, by omega⟩)).pmf (z ⟨e₂ + m + i.val, by omega⟩) := fun i => by
        unfold fiveIntervalCoordTrans; dsimp only [ez, Equiv.coe_fn_symm_mk]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        have hidx1 : (⟨e₂ + m + i.val - e₁ - m, by omega⟩ : Fin m) = ⟨s + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨e₂ + m + i.val - e₂ - m, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]
      simp_rw [hf1, hf2, hf3, hf4, hf5]; ring
    dsimp only [Jpair, prodBlockDist, P_all, ProbDist.prod, P_ov, P_cr1, P_cr2, P_n1, P_n2, eAll, Equiv.coe_fn_mk, toBlocks, DMC.joint]
    rw [hp_split, hq_split, hz_split]
    simp_rw [Finset.prod_mul_distrib]
    ring
  -- Now `Jpair.map eAll = P_all`!
  have hJpair_eq : Jpair.map eAll = P_all := by
    unfold ProbDist.map; congr; funext b
    rw [Finset.sum_eq_single (eAll.symm b)]
    · rw [if_pos (eAll.apply_symm_apply b)]
      have heq : eAll (eAll.symm b) = b := eAll.apply_symm_apply b
      rcases hx : eAll.symm b with ⟨⟨u₁, u₂⟩, z⟩
      rw [hx] at heq
      rw [hJpair_pmf, heq]; rfl
    · intro x _ hne; split_ifs with h
      · exfalso; apply hne; exact (Equiv.eq_symm_apply eAll).mpr h
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Compute entropies of `Jpair`, `Jpair.snd` (`Z_e`), `U₁, Z_e`, `U₂, Z_e`, `U₁`, `U₂` via `P_all`!
  let Hnoise := shannonEntropy P_n1 + shannonEntropy P_n2
  have hH_all : shannonEntropy Jpair =
      (∑ j : Fin (m - s), shannonEntropy (W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩)))) +
      (∑ k : Fin s, shannonEntropy ((margDMC1 W (q ⟨m - s + k.val, by omega⟩)).joint (p ⟨k.val, by omega⟩))) +
      (∑ k : Fin s, shannonEntropy ((margDMC2 W (p ⟨k.val, by omega⟩)).joint (q ⟨m - s + k.val, by omega⟩))) +
      Hnoise := by
    rw [← shannonEntropy_map_equiv eAll Jpair, hJpair_eq, shannonEntropy_prod4, shannonEntropy_prod,
      shannonEntropy_fintype_prod, shannonEntropy_fintype_prod, shannonEntropy_fintype_prod]
  -- Marginal `Z_e`: push `P_all` along `(ov, cr1, cr2, n1, n2) ↦ (ov.2, cr1.2, cr2.2, n1, n2)`
  have hH_Z : shannonEntropy Jpair.snd =
      (∑ j : Fin (m - s), shannonEntropy (W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))).snd) +
      (∑ k : Fin s, shannonEntropy ((margDMC1 W (q ⟨m - s + k.val, by omega⟩)).joint (p ⟨k.val, by omega⟩)).snd) +
      (∑ k : Fin s, shannonEntropy ((margDMC2 W (p ⟨k.val, by omega⟩)).joint (q ⟨m - s + k.val, by omega⟩)).snd) +
      Hnoise := by
    let eZ : (Fin (m + d_m) → Y) ≃ (Fin (m - s) → Y) × (Fin s → Y) × (Fin s → Y) × (Fin e₁ → Y) × (Fin (d_m - e₂) → Y) :=
      { toFun := fun z =>
          (fun j => z ⟨e₂ + j.val, by omega⟩, fun k => z ⟨e₁ + k.val, by omega⟩,
           fun k => z ⟨e₁ + m + k.val, by omega⟩, fun i => z ⟨i.val, by omega⟩,
           fun i => z ⟨e₂ + m + i.val, by omega⟩)
        invFun := fun ⟨ov, cr1, cr2, n1, n2⟩ t =>
          if h1 : t.val < e₁ then n1 ⟨t.val, h1⟩
          else if h2 : t.val < e₂ then cr1 ⟨t.val - e₁, by omega⟩
          else if h3 : t.val < e₁ + m then ov ⟨t.val - e₂, by omega⟩
          else if h4 : t.val < e₂ + m then cr2 ⟨t.val - e₁ - m, by omega⟩
          else n2 ⟨t.val - e₂ - m, by omega⟩
        left_inv := fun z => by
          funext t; dsimp only
          by_cases h1 : t.val < e₁
          · rw [dif_pos h1]
          · rw [dif_neg h1]; by_cases h2 : t.val < e₂
            · rw [dif_pos h2]; congr 1; apply Fin.ext; dsimp; omega
            · rw [dif_neg h2]; by_cases h3 : t.val < e₁ + m
              · rw [dif_pos h3]; congr 1; apply Fin.ext; dsimp; omega
              · rw [dif_neg h3]; by_cases h4 : t.val < e₂ + m
                · rw [dif_pos h4]; congr 1; apply Fin.ext; dsimp; omega
                · rw [dif_neg h4]; congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun ⟨ov, cr1, cr2, n1, n2⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
          · funext j; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by have := j.isLt; omega)]
            congr 1; apply Fin.ext; dsimp; omega
          · funext k; dsimp only; rw [dif_neg (by omega), dif_pos (by have := k.isLt; omega)]
            congr 1; apply Fin.ext; dsimp; omega
          · funext k; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by have := k.isLt; omega)]
            congr 1; apply Fin.ext; dsimp; omega
          · funext i; dsimp only; rw [dif_pos i.isLt]
          · funext i; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            congr 1; apply Fin.ext; dsimp; omega }
    have hmapZ : Jpair.snd.map eZ =
        (P_ov.map (fun f j => (f j).2)).prod
        ((P_cr1.map (fun f k => (f k).2)).prod
         ((P_cr2.map (fun f k => (f k).2)).prod (P_n1.prod P_n2))) := by
      rw [← probDist_map_snd, map_comp_eq]
      have hcomp : eZ ∘ Prod.snd =
          (fun b : (Fin (m - s) → (X₁ × X₂) × Y) × (Fin s → X₁ × Y) × (Fin s → X₂ × Y) × (Fin e₁ → Y) × (Fin (d_m - e₂) → Y) =>
            (fun j => (b.1 j).2, fun k => (b.2.1 k).2, fun k => (b.2.2.1 k).2, b.2.2.2.1, b.2.2.2.2)) ∘ eAll := rfl
      rw [hcomp, ← map_comp_eq, hJpair_eq]
      dsimp only [P_all]
      simpa only [map_id_eq, id_eq] using probDist_prod5_map P_ov P_cr1 P_cr2 P_n1 P_n2
        (fun f j => (f j).2) (fun f k => (f k).2) (fun f k => (f k).2) id id
    rw [← shannonEntropy_map_equiv eZ, hmapZ, shannonEntropy_prod4, shannonEntropy_prod,
      probDist_pi_map, probDist_pi_map, probDist_pi_map,
      shannonEntropy_fintype_prod, shannonEntropy_fintype_prod, shannonEntropy_fintype_prod]
    simp_rw [probDist_map_snd]; ring
  -- Entropies of `U₁` and `U₂`
  have hH_U1 : shannonEntropy (prodBlockDist p) =
      (∑ j : Fin (m - s), shannonEntropy (p ⟨s + j.val, by omega⟩)) +
      (∑ k : Fin s, shannonEntropy (p ⟨k.val, by omega⟩)) := by
    rw [show shannonEntropy (prodBlockDist p) = ∑ k : Fin m, shannonEntropy (p k) from
      shannonEntropy_fintype_prod p]
    let ep : Fin m ≃ Fin (m - s) ⊕ Fin s :=
      { toFun := fun k => if h : k.val < s then Sum.inr ⟨k.val, h⟩ else Sum.inl ⟨k.val - s, by omega⟩
        invFun := fun x => match x with | Sum.inl j => ⟨s + j.val, by omega⟩ | Sum.inr k => ⟨k.val, by omega⟩
        left_inv := fun k => by by_cases h : k.val < s <;> simp [h] <;> apply Fin.ext <;> dsimp <;> omega
        right_inv := fun x => by cases x with
          | inl j => simp [show ¬ s + j.val < s by omega]
          | inr k => simp [k.isLt] }
    let g : Fin (m - s) ⊕ Fin s → ℝ := fun x => match x with
      | Sum.inl j => shannonEntropy (p ⟨s + j.val, by omega⟩)
      | Sum.inr k => shannonEntropy (p ⟨k.val, by omega⟩)
    refine (Fintype.sum_equiv ep _ g fun k => ?_).trans (Fintype.sum_sum_type g)
    dsimp only [ep, Equiv.coe_fn_mk, g]; by_cases h : k.val < s
    · rw [dif_pos h]
    · rw [dif_neg h]
      have hidx : (⟨s + (k.val - s), by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      simp only [hidx]
  have hH_U2 : shannonEntropy (prodBlockDist q) =
      (∑ j : Fin (m - s), shannonEntropy (q ⟨j.val, by omega⟩)) +
      (∑ k : Fin s, shannonEntropy (q ⟨m - s + k.val, by omega⟩)) := by
    rw [show shannonEntropy (prodBlockDist q) = ∑ k : Fin m, shannonEntropy (q k) from
      shannonEntropy_fintype_prod q]
    let eq_ : Fin m ≃ Fin (m - s) ⊕ Fin s :=
      { toFun := fun k => if h : k.val < m - s then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - (m - s), by omega⟩
        invFun := fun x => match x with | Sum.inl j => ⟨j.val, by omega⟩ | Sum.inr k => ⟨m - s + k.val, by omega⟩
        left_inv := fun k => by by_cases h : k.val < m - s <;> simp [h] <;> apply Fin.ext <;> dsimp <;> omega
        right_inv := fun x => by cases x with
          | inl j => simp [j.isLt]
          | inr k => simp [show ¬ m - s + k.val < m - s by omega] }
    let g : Fin (m - s) ⊕ Fin s → ℝ := fun x => match x with
      | Sum.inl j => shannonEntropy (q ⟨j.val, by omega⟩)
      | Sum.inr k => shannonEntropy (q ⟨m - s + k.val, by omega⟩)
    refine (Fintype.sum_equiv eq_ _ g fun k => ?_).trans (Fintype.sum_sum_type g)
    dsimp only [eq_, Equiv.coe_fn_mk, g]; by_cases h : k.val < m - s
    · rw [dif_pos h]
    · rw [dif_neg h]
      have hidx : (⟨m - s + (k.val - (m - s)), by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      simp only [hidx]
  -- Reindex `∑ k : Fin m, macF_S W S (p k) (q ((k + m - s) % m))` into `Fin (m - s)` + `Fin s`!
  have hsum_fS : (∑ k : Fin m, macF_S W S (p k) (q ⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩)) =
      (∑ j : Fin (m - s), macF_S W S (p ⟨s + j.val, by omega⟩) (q ⟨j.val, by omega⟩)) +
      (∑ k : Fin s, macF_S W S (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩)) := by
    let ep : Fin m ≃ Fin (m - s) ⊕ Fin s :=
      { toFun := fun k => if h : k.val < s then Sum.inr ⟨k.val, h⟩ else Sum.inl ⟨k.val - s, by omega⟩
        invFun := fun x => match x with | Sum.inl j => ⟨s + j.val, by omega⟩ | Sum.inr k => ⟨k.val, by omega⟩
        left_inv := fun k => by by_cases h : k.val < s <;> simp [h] <;> apply Fin.ext <;> dsimp <;> omega
        right_inv := fun x => by cases x with
          | inl j => simp [show ¬ s + j.val < s by omega]
          | inr k => simp [k.isLt] }
    let g : Fin (m - s) ⊕ Fin s → ℝ := fun x => match x with
      | Sum.inl j => macF_S W S (p ⟨s + j.val, by omega⟩) (q ⟨j.val, by omega⟩)
      | Sum.inr k => macF_S W S (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩)
    refine (Fintype.sum_equiv ep _ g fun k => ?_).trans (Fintype.sum_sum_type g)
    dsimp only [ep, Equiv.coe_fn_mk, g]; by_cases h : k.val < s
    · rw [dif_pos h]
      have hidx : (⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - s + k.val, by omega⟩ :=
        Fin.ext (by dsimp only; rw [show k.val + m - s = m - s + k.val by omega, Nat.mod_eq_of_lt (by omega)])
      simp only [Fin.eta, hidx]
    · rw [dif_neg h]
      have hidx1 : (⟨s + (k.val - s), by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨k.val - s, by omega⟩ :=
        Fin.ext (by dsimp only; rw [show k.val + m - s = (k.val - s) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      simp only [hidx1, hidx2]
  -- Evaluate `S = s12` directly from `hH_all`, `hH_Z`, `hH_U1`, `hH_U2`!
  -- And for `S = s1` and `S = s2`, similarly compute `H(U₂, Z_e)` and `H(U₁, Z_e)`!
  cases S with
  | s12 =>
    dsimp only [shortJ_S]
    change mutualInfo Jpair = _
    unfold mutualInfo
    have hfst : Jpair.fst = (prodBlockDist p).prod (prodBlockDist q) := by
      have heff := shortBlockJoint_eq_effDMC W hd (prodBlockDist p) (prodBlockDist q) e₁ e₂ he₁ he₂
      change (J.map (fun t => ((t.1, t.2.1), t.2.2))).fst = _
      rw [heff, dmc_joint_fst]
    rw [hfst, shannonEntropy_prod, hH_U1, hH_U2, hH_Z, hH_all, hsum_fS]
    -- Match each `j : Fin (m - s)` with `macF_S W .s12` and each `k : Fin s` with `I(X₁; Y) + I(X₂; Y) = f_{s12} - Δ`!
    have hov_eq : ∀ j : Fin (m - s),
        shannonEntropy (p ⟨s + j.val, by omega⟩) + shannonEntropy (q ⟨j.val, by omega⟩) +
          shannonEntropy (W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))).snd -
          shannonEntropy (W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))) =
        macF_S W .s12 (p ⟨s + j.val, by omega⟩) (q ⟨j.val, by omega⟩) := fun j => by
      dsimp only [macF_S, mutualInfo]; rw [dmc_joint_fst, shannonEntropy_prod]
    have hcr_eq : ∀ k : Fin s,
        shannonEntropy (p ⟨k.val, by omega⟩) + shannonEntropy (q ⟨m - s + k.val, by omega⟩) +
          shannonEntropy ((margDMC1 W (q ⟨m - s + k.val, by omega⟩)).joint (p ⟨k.val, by omega⟩)).snd +
          shannonEntropy ((margDMC2 W (p ⟨k.val, by omega⟩)).joint (q ⟨m - s + k.val, by omega⟩)).snd -
          shannonEntropy ((margDMC1 W (q ⟨m - s + k.val, by omega⟩)).joint (p ⟨k.val, by omega⟩)) -
          shannonEntropy ((margDMC2 W (p ⟨k.val, by omega⟩)).joint (q ⟨m - s + k.val, by omega⟩)) =
        macF_S W .s12 (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩) -
          macCondDep W (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩) := fun k => by
      have hc := (crossing_identities W (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩)).2.2
      rw [← margDMC1_joint_eq, ← margDMC2_joint_eq] at hc
      unfold mutualInfo at hc
      rw [dmc_joint_fst, dmc_joint_fst] at hc
      linarith
    have h1 := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hov_eq j)
    have h2 := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hcr_eq k)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2
    linarith
  | s1 =>
    -- Compute `H(U₂, Z_e)` from `P_all` via `(ov, cr1, cr2, n1, n2) ↦ ((ov.1.2, ov.2), cr1.2, cr2, n1, n2)`!
    let e2Z : ((Fin m → X₂) × (Fin (m + d_m) → Y)) ≃
        (Fin (m - s) → X₂ × Y) × (Fin s → Y) × (Fin s → X₂ × Y) × (Fin e₁ → Y) × (Fin (d_m - e₂) → Y) :=
      { toFun := fun ⟨u₂, z⟩ =>
          (fun j => (u₂ ⟨j.val, by omega⟩, z ⟨e₂ + j.val, by omega⟩),
           fun k => z ⟨e₁ + k.val, by omega⟩,
           fun k => (u₂ ⟨m - s + k.val, by omega⟩, z ⟨e₁ + m + k.val, by omega⟩),
           fun i => z ⟨i.val, by omega⟩,
           fun i => z ⟨e₂ + m + i.val, by omega⟩)
        invFun := fun ⟨ov, cr1, cr2, n1, n2⟩ =>
          (fun k => if h : k.val < m - s then (ov ⟨k.val, h⟩).1 else (cr2 ⟨k.val - (m - s), by omega⟩).1,
           fun t =>
            if h1 : t.val < e₁ then n1 ⟨t.val, h1⟩
            else if h2 : t.val < e₂ then cr1 ⟨t.val - e₁, by omega⟩
            else if h3 : t.val < e₁ + m then (ov ⟨t.val - e₂, by omega⟩).2
            else if h4 : t.val < e₂ + m then (cr2 ⟨t.val - e₁ - m, by omega⟩).2
            else n2 ⟨t.val - e₂ - m, by omega⟩)
        left_inv := fun ⟨u₂, z⟩ => by
          refine Prod.ext ?_ ?_
          · funext k; dsimp only; by_cases h : k.val < m - s
            · rw [dif_pos h]
            · rw [dif_neg h]; congr 1; apply Fin.ext; dsimp; omega
          · funext t; dsimp only
            by_cases h1 : t.val < e₁
            · rw [dif_pos h1]
            · rw [dif_neg h1]; by_cases h2 : t.val < e₂
              · rw [dif_pos h2]; congr 1; apply Fin.ext; dsimp; omega
              · rw [dif_neg h2]; by_cases h3 : t.val < e₁ + m
                · rw [dif_pos h3]; congr 1; apply Fin.ext; dsimp; omega
                · rw [dif_neg h3]; by_cases h4 : t.val < e₂ + m
                  · rw [dif_pos h4]; congr 1; apply Fin.ext; dsimp; omega
                  · rw [dif_neg h4]; congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun ⟨ov, cr1, cr2, n1, n2⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
          · funext j; dsimp only
            rw [dif_pos j.isLt, dif_neg (by omega), dif_neg (by omega), dif_pos (by have := j.isLt; omega)]
            have h1 : (⟨e₂ + j.val - e₂, by omega⟩ : Fin (m - s)) = j := Fin.ext (by dsimp; omega)
            rw [h1]
          · funext k; dsimp only; rw [dif_neg (by omega), dif_pos (by have := k.isLt; omega)]
            congr 1; apply Fin.ext; dsimp; omega
          · funext k; dsimp only
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by have := k.isLt; omega)]
            have h1 : (⟨m - s + k.val - (m - s), by omega⟩ : Fin s) = k := Fin.ext (by dsimp; omega)
            have h2 : (⟨e₁ + m + k.val - e₁ - m, by omega⟩ : Fin s) = k := Fin.ext (by dsimp; omega)
            rw [h1, h2]
          · funext i; dsimp only; rw [dif_pos i.isLt]
          · funext i; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            congr 1; apply Fin.ext; dsimp; omega }
    have hH_U2Z : shannonEntropy (J.map (fun t => (t.2.1, t.2.2))) =
        (∑ j : Fin (m - s), shannonEntropy ((W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))).map (fun t => (t.1.2, t.2)))) +
        (∑ k : Fin s, shannonEntropy ((margDMC1 W (q ⟨m - s + k.val, by omega⟩)).joint (p ⟨k.val, by omega⟩)).snd) +
        (∑ k : Fin s, shannonEntropy ((margDMC2 W (p ⟨k.val, by omega⟩)).joint (q ⟨m - s + k.val, by omega⟩))) +
        Hnoise := by
      have hmap2Z : (J.map (fun t => (t.2.1, t.2.2))).map e2Z =
          (P_ov.map (fun f j => ((f j).1.2, (f j).2))).prod
          ((P_cr1.map (fun f k => (f k).2)).prod (P_cr2.prod (P_n1.prod P_n2))) := by
        have h1 : (J.map (fun t => (t.2.1, t.2.2))).map e2Z =
            (Jpair.map eAll).map (fun b => (fun j => ((b.1 j).1.2, (b.1 j).2), fun k => (b.2.1 k).2, b.2.2.1, b.2.2.2.1, b.2.2.2.2)) := by
          rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
        rw [h1, hJpair_eq]; dsimp only [P_all]
        simpa only [map_id_eq, id_eq] using probDist_prod5_map P_ov P_cr1 P_cr2 P_n1 P_n2
          (fun f j => ((f j).1.2, (f j).2)) (fun f k => (f k).2) id id id
      rw [← shannonEntropy_map_equiv e2Z, hmap2Z, shannonEntropy_prod4, shannonEntropy_prod,
        probDist_pi_map _ (fun t : (X₁ × X₂) × Y => (t.1.2, t.2)), probDist_pi_map,
        shannonEntropy_fintype_prod, shannonEntropy_fintype_prod, shannonEntropy_fintype_prod]
      simp_rw [probDist_map_snd]; ring
    dsimp only [shortJ_S, condMutualInfo]
    -- Simplify `shortJ_S .s1 = H(U₁) + H(U₂, Z) - H(U₁, U₂, Z)`!
    have hJe : shannonEntropy (J.map (fun t => (t.1, t.2.2, t.2.1))) = shannonEntropy Jpair := by
      let e : ((Fin m → X₁) × (Fin m → X₂) × (Fin (m + d_m) → Y)) ≃
          ((Fin m → X₁) × (Fin (m + d_m) → Y) × (Fin m → X₂)) :=
        { toFun := fun t => (t.1, t.2.2, t.2.1), invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      let e' : ((Fin m → X₁) × (Fin m → X₂) × (Fin (m + d_m) → Y)) ≃
          (((Fin m → X₁) × (Fin m → X₂)) × (Fin (m + d_m) → Y)) :=
        { toFun := fun t => ((t.1, t.2.1), t.2.2), invFun := fun t => (t.1.1, t.1.2, t.2)
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      exact (shannonEntropy_map_equiv e J).trans (shannonEntropy_map_equiv e' J).symm
    have hm1 : (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.2)) =
        (prodBlockDist p).prod (prodBlockDist q) := by
      have heff := shortBlockJoint_eq_effDMC W hd (prodBlockDist p) (prodBlockDist q) e₁ e₂ he₁ he₂
      rw [map_comp_eq]
      have h1 : (J.map (fun t => ((t.1, t.2.1), t.2.2))).fst = (prodBlockDist p).prod (prodBlockDist q) := by
        rw [heff, dmc_joint_fst]
      rw [← h1, ← probDist_map_fst, map_comp_eq]; rfl
    have hm2 : (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2) = prodBlockDist q := by
      rw [map_comp_eq]
      have h1 : ((J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.2))).snd = prodBlockDist q := by
        rw [hm1, probDist_prod_snd]
      rw [← h1, ← probDist_map_snd, map_comp_eq, map_comp_eq]; rfl
    have hm3 : (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.2.1, t.2.2)) =
        (J.map (fun t => (t.2.1, t.2.2))).map Prod.swap := by
      rw [map_comp_eq, map_comp_eq]; rfl
    rw [hJe, hm1, hm2, hm3, shannonEntropy_swap, shannonEntropy_prod, hH_U1, hH_U2Z, hH_all, hsum_fS]
    have hov_eq : ∀ j : Fin (m - s),
        shannonEntropy (p ⟨s + j.val, by omega⟩) +
          shannonEntropy ((W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))).map (fun t => (t.1.2, t.2))) -
          shannonEntropy (W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))) =
        macF_S W .s1 (p ⟨s + j.val, by omega⟩) (q ⟨j.val, by omega⟩) := fun j => by
      have hc := (crossing_identities W (p ⟨s + j.val, by omega⟩) (q ⟨j.val, by omega⟩)).1
      dsimp only [macF_S, condMutualInfo]
      let Jj := W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))
      let ej : ((X₁ × X₂) × Y) ≃ (X₁ × Y × X₂) :=
        { toFun := fun t => (t.1.1, t.2, t.1.2), invFun := fun t => ((t.1, t.2.2), t.2.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      have hje : shannonEntropy (Jj.map (fun t => (t.1.1, t.2, t.1.2))) = shannonEntropy Jj :=
        shannonEntropy_map_equiv ej Jj
      have h1 : (Jj.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2)) =
          (p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩) := by
        rw [map_comp_eq]
        change Jj.map Prod.fst = _; rw [probDist_map_fst, dmc_joint_fst]
      have h2 : (Jj.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2) = q ⟨j.val, by omega⟩ := by
        rw [map_comp_eq]
        change Jj.map (Prod.snd ∘ Prod.fst) = _; rw [← map_comp_eq, probDist_map_fst, dmc_joint_fst, probDist_map_snd, probDist_prod_snd]
      have h3 : (Jj.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2)) =
          (Jj.map (fun t => (t.1.2, t.2))).map Prod.swap := by rw [map_comp_eq, map_comp_eq]; rfl
      rw [hje, h1, h2, h3, shannonEntropy_swap, shannonEntropy_prod]; ring
    have hcr_eq : ∀ k : Fin s,
        shannonEntropy (p ⟨k.val, by omega⟩) +
          shannonEntropy ((margDMC1 W (q ⟨m - s + k.val, by omega⟩)).joint (p ⟨k.val, by omega⟩)).snd -
          shannonEntropy ((margDMC1 W (q ⟨m - s + k.val, by omega⟩)).joint (p ⟨k.val, by omega⟩)) =
        macF_S W .s1 (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩) -
          macCondDep W (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩) := fun k => by
      have hc := (crossing_identities W (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩)).1
      rw [← margDMC1_joint_eq] at hc; unfold mutualInfo at hc; rw [dmc_joint_fst] at hc; linarith
    have h1 := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hov_eq j)
    have h2 := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hcr_eq k)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2
    linarith
  | s2 =>
    -- Symmetric to `s1` via `H(U₁, Z_e)`!
    let e1Z : ((Fin m → X₁) × (Fin (m + d_m) → Y)) ≃
        (Fin (m - s) → X₁ × Y) × (Fin s → X₁ × Y) × (Fin s → Y) × (Fin e₁ → Y) × (Fin (d_m - e₂) → Y) :=
      { toFun := fun ⟨u₁, z⟩ =>
          (fun j => (u₁ ⟨s + j.val, by omega⟩, z ⟨e₂ + j.val, by omega⟩),
           fun k => (u₁ ⟨k.val, by omega⟩, z ⟨e₁ + k.val, by omega⟩),
           fun k => z ⟨e₁ + m + k.val, by omega⟩,
           fun i => z ⟨i.val, by omega⟩,
           fun i => z ⟨e₂ + m + i.val, by omega⟩)
        invFun := fun ⟨ov, cr1, cr2, n1, n2⟩ =>
          (fun k => if h : k.val < s then (cr1 ⟨k.val, h⟩).1 else (ov ⟨k.val - s, by omega⟩).1,
           fun t =>
            if h1 : t.val < e₁ then n1 ⟨t.val, h1⟩
            else if h2 : t.val < e₂ then (cr1 ⟨t.val - e₁, by omega⟩).2
            else if h3 : t.val < e₁ + m then (ov ⟨t.val - e₂, by omega⟩).2
            else if h4 : t.val < e₂ + m then cr2 ⟨t.val - e₁ - m, by omega⟩
            else n2 ⟨t.val - e₂ - m, by omega⟩)
        left_inv := fun ⟨u₁, z⟩ => by
          refine Prod.ext ?_ ?_
          · funext k; dsimp only; by_cases h : k.val < s
            · rw [dif_pos h]
            · rw [dif_neg h]; congr 1; apply Fin.ext; dsimp; omega
          · funext t; dsimp only
            by_cases h1 : t.val < e₁
            · rw [dif_pos h1]
            · rw [dif_neg h1]; by_cases h2 : t.val < e₂
              · rw [dif_pos h2]; congr 1; apply Fin.ext; dsimp; omega
              · rw [dif_neg h2]; by_cases h3 : t.val < e₁ + m
                · rw [dif_pos h3]; congr 1; apply Fin.ext; dsimp; omega
                · rw [dif_neg h3]; by_cases h4 : t.val < e₂ + m
                  · rw [dif_pos h4]; congr 1; apply Fin.ext; dsimp; omega
                  · rw [dif_neg h4]; congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun ⟨ov, cr1, cr2, n1, n2⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
          · funext j; dsimp only
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by have := j.isLt; omega)]
            have h1 : (⟨s + j.val - s, by omega⟩ : Fin (m - s)) = j := Fin.ext (by dsimp; omega)
            have h2 : (⟨e₂ + j.val - e₂, by omega⟩ : Fin (m - s)) = j := Fin.ext (by dsimp; omega)
            rw [h1, h2]
          · funext k; dsimp only; rw [dif_pos k.isLt, dif_neg (by omega), dif_pos (by have := k.isLt; omega)]
            have h1 : (⟨e₁ + k.val - e₁, by omega⟩ : Fin s) = k := Fin.ext (by dsimp; omega)
            rw [h1]
          · funext k; dsimp only
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by have := k.isLt; omega)]
            congr 1; apply Fin.ext; dsimp; omega
          · funext i; dsimp only; rw [dif_pos i.isLt]
          · funext i; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            congr 1; apply Fin.ext; dsimp; omega }
    have hH_U1Z : shannonEntropy (J.map (fun t => (t.1, t.2.2))) =
        (∑ j : Fin (m - s), shannonEntropy ((W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))).map (fun t => (t.1.1, t.2)))) +
        (∑ k : Fin s, shannonEntropy ((margDMC1 W (q ⟨m - s + k.val, by omega⟩)).joint (p ⟨k.val, by omega⟩))) +
        (∑ k : Fin s, shannonEntropy ((margDMC2 W (p ⟨k.val, by omega⟩)).joint (q ⟨m - s + k.val, by omega⟩)).snd) +
        Hnoise := by
      have hmap1Z : (J.map (fun t => (t.1, t.2.2))).map e1Z =
          (P_ov.map (fun f j => ((f j).1.1, (f j).2))).prod
          (P_cr1.prod ((P_cr2.map (fun f k => (f k).2)).prod (P_n1.prod P_n2))) := by
        have h1 : (J.map (fun t => (t.1, t.2.2))).map e1Z =
            (Jpair.map eAll).map (fun b => (fun j => ((b.1 j).1.1, (b.1 j).2), b.2.1, fun k => (b.2.2.1 k).2, b.2.2.2.1, b.2.2.2.2)) := by
          rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
        rw [h1, hJpair_eq]; dsimp only [P_all]
        simpa only [map_id_eq, id_eq] using probDist_prod5_map P_ov P_cr1 P_cr2 P_n1 P_n2
          (fun f j => ((f j).1.1, (f j).2)) id (fun f k => (f k).2) id id
      rw [← shannonEntropy_map_equiv e1Z, hmap1Z, shannonEntropy_prod4, shannonEntropy_prod,
        probDist_pi_map _ (fun t : (X₁ × X₂) × Y => (t.1.1, t.2)), probDist_pi_map,
        shannonEntropy_fintype_prod, shannonEntropy_fintype_prod, shannonEntropy_fintype_prod]
      simp_rw [probDist_map_snd]; ring
    dsimp only [shortJ_S, condMutualInfo]
    have hJe : shannonEntropy (J.map (fun t => (t.2.1, t.2.2, t.1))) = shannonEntropy Jpair := by
      let e : ((Fin m → X₁) × (Fin m → X₂) × (Fin (m + d_m) → Y)) ≃
          ((Fin m → X₂) × (Fin (m + d_m) → Y) × (Fin m → X₁)) :=
        { toFun := fun t => (t.2.1, t.2.2, t.1), invFun := fun t => (t.2.2, t.1, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      let e' : ((Fin m → X₁) × (Fin m → X₂) × (Fin (m + d_m) → Y)) ≃
          (((Fin m → X₁) × (Fin m → X₂)) × (Fin (m + d_m) → Y)) :=
        { toFun := fun t => ((t.1, t.2.1), t.2.2), invFun := fun t => (t.1.1, t.1.2, t.2)
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      exact (shannonEntropy_map_equiv e J).trans (shannonEntropy_map_equiv e' J).symm
    have hm1 : (J.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.1, t.2.2)) =
        ((prodBlockDist p).prod (prodBlockDist q)).map Prod.swap := by
      have heff := shortBlockJoint_eq_effDMC W hd (prodBlockDist p) (prodBlockDist q) e₁ e₂ he₁ he₂
      rw [map_comp_eq]
      have h1 : (J.map (fun t => ((t.1, t.2.1), t.2.2))).fst = (prodBlockDist p).prod (prodBlockDist q) := by
        rw [heff, dmc_joint_fst]
      rw [← h1, ← probDist_map_fst, map_comp_eq, map_comp_eq]; rfl
    have hm2 : (J.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => t.2.2) = prodBlockDist p := by
      rw [map_comp_eq]
      have h1 : ((J.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.1, t.2.2))).snd = prodBlockDist p := by
        rw [hm1, snd_map_swap, probDist_prod_fst]
      rw [← h1, ← probDist_map_snd, map_comp_eq, map_comp_eq]; rfl
    have hm3 : (J.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.2.1, t.2.2)) =
        (J.map (fun t => (t.1, t.2.2))).map Prod.swap := by
      rw [map_comp_eq, map_comp_eq]; rfl
    rw [hJe, hm1, hm2, hm3, shannonEntropy_swap, shannonEntropy_swap, shannonEntropy_prod, hH_U2, hH_U1Z, hH_all, hsum_fS]
    have hov_eq : ∀ j : Fin (m - s),
        shannonEntropy (q ⟨j.val, by omega⟩) +
          shannonEntropy ((W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))).map (fun t => (t.1.1, t.2))) -
          shannonEntropy (W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))) =
        macF_S W .s2 (p ⟨s + j.val, by omega⟩) (q ⟨j.val, by omega⟩) := fun j => by
      dsimp only [macF_S, condMutualInfo]
      let Jj := W.joint ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩))
      let ej : ((X₁ × X₂) × Y) ≃ (X₂ × Y × X₁) :=
        { toFun := fun t => (t.1.2, t.2, t.1.1), invFun := fun t => ((t.2.2, t.1), t.2.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      have hje : shannonEntropy (Jj.map (fun t => (t.1.2, t.2, t.1.1))) = shannonEntropy Jj :=
        shannonEntropy_map_equiv ej Jj
      have h1 : (Jj.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.1, t.2.2)) =
          ((p ⟨s + j.val, by omega⟩).prod (q ⟨j.val, by omega⟩)).map Prod.swap := by
        rw [map_comp_eq]
        change Jj.map (Prod.swap ∘ Prod.fst) = _; rw [← map_comp_eq, probDist_map_fst, dmc_joint_fst]
      have h2 : (Jj.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => t.2.2) = p ⟨s + j.val, by omega⟩ := by
        rw [map_comp_eq]
        change Jj.map (Prod.fst ∘ Prod.fst) = _; rw [← map_comp_eq, probDist_map_fst, probDist_map_fst, dmc_joint_fst, probDist_prod_fst]
      have h3 : (Jj.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2)) =
          (Jj.map (fun t => (t.1.1, t.2))).map Prod.swap := by rw [map_comp_eq, map_comp_eq]; rfl
      rw [hje, h1, h2, h3, shannonEntropy_swap, shannonEntropy_swap, shannonEntropy_prod]; ring
    have hcr_eq : ∀ k : Fin s,
        shannonEntropy (q ⟨m - s + k.val, by omega⟩) +
          shannonEntropy ((margDMC2 W (p ⟨k.val, by omega⟩)).joint (q ⟨m - s + k.val, by omega⟩)).snd -
          shannonEntropy ((margDMC2 W (p ⟨k.val, by omega⟩)).joint (q ⟨m - s + k.val, by omega⟩)) =
        macF_S W .s2 (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩) -
          macCondDep W (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩) := fun k => by
      have hc := (crossing_identities W (p ⟨k.val, by omega⟩) (q ⟨m - s + k.val, by omega⟩)).2.1
      rw [← margDMC2_joint_eq] at hc; unfold mutualInfo at hc; rw [dmc_joint_fst] at hc; linarith
    have h1 := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hov_eq j)
    have h2 := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hcr_eq k)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2
    linarith

/-- Corollary (Theorem 2(1) product-law lower bound): for `e₁ ≤ e₂ ≤ d_m`,
    `shortJ_S ≥ ∑ k, f_S(p_k, q_{(k + m - s) % m}) - (e₂ - e₁) * Δ(W)`. -/
theorem five_interval_lower_le [Nonempty X₁] [Nonempty X₂] (W : MACChannel X₁ X₂ Y)
    {m d_m : ℕ} (hd : d_m < m) (p : Fin m → ProbDist X₁) (q : Fin m → ProbDist X₂)
    (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) (hle : e₁ ≤ e₂) :
    (∑ k : Fin m, macF_S W S (p k) (q ⟨(k.val + m - (e₂ - e₁)) % m, Nat.mod_lt _ (by omega)⟩)) -
      ((e₂ - e₁ : ℕ) : ℝ) * condDepParam W ≤
    shortJ_S W hd (prodBlockDist p) (prodBlockDist q) S e₁ e₂ he₁ he₂ := by
  rw [five_interval_exact_le W hd p q S e₁ e₂ he₁ he₂ hle]
  have hsum : ∑ k : Fin (e₂ - e₁), macCondDep W (p ⟨k.val, by omega⟩) (q ⟨m - (e₂ - e₁) + k.val, by omega⟩) ≤
      ((e₂ - e₁ : ℕ) : ℝ) * condDepParam W := by
    calc _ ≤ ∑ _k : Fin (e₂ - e₁), condDepParam W :=
            Finset.sum_le_sum fun k _ => macCondDep_le_condDepParam W _ _
      _ = ((e₂ - e₁ : ℕ) : ℝ) * condDepParam W := by simp
  linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
