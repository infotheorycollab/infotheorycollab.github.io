import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.ChannelBasics

/-!
# Lemma 1(1): Subadditivity, Fekete Limit, and Block-Boundary Bracket

Proves the first part of Lemma 1 (`lem:basic-identities`) in `main.tex`:
* `idsMaxMI_subadd`: `J_{m + n} ≤ J_m + J_n`.
* `idsCapacity_eq_tendsto`: `J_n / n → C_IDS` as `n → ∞` (Fekete's subadditive lemma).
* `lengthEntropy_le_log2`: `H(L) ≤ log2 (2 * n + 1)`.
* `idsCapacity_ge_div_sub_lengthEntropy`: `(I_P(X^n; Y) - H(L)) / n ≤ C_IDS` for `n ≥ 1`.
* `idsMaxMI_sub_lengthEntropy_le`: `J_n - H(L) ≤ n * C_IDS ≤ J_n`.
-/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ### Reusable `ProbDist` / `mutualInfo` algebra helpers -/

lemma probDist_map_id {α : Type*} [Fintype α] (P : ProbDist α) : P.map id = P := by
  apply probDist_ext; intro a
  simp [ProbDist.map]

lemma probDist_map_pair_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : α → γ) :
    (P.map (fun a => (f a, g a))).fst = P.map f := by
  apply probDist_ext; intro b
  simp only [ProbDist.fst, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hb : f a = b
  · simp [hb]
  · simp [hb]

lemma probDist_map_pair_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : α → γ) :
    (P.map (fun a => (f a, g a))).snd = P.map g := by
  apply probDist_ext; intro c
  simp only [ProbDist.snd, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hc : g a = c
  · simp [hc]
  · simp [hc]

lemma probDist_fst_eq_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.fst = P.map Prod.fst := by
  apply probDist_ext; intro a
  simp only [ProbDist.fst, ProbDist.map, Fintype.sum_prod_type]
  have : ∀ a' : α, (∑ b : β, if a' = a then P.pmf (a', b) else 0) =
      if a' = a then ∑ b : β, P.pmf (a, b) else 0 := by
    intro a'; by_cases h : a' = a
    · subst h; simp
    · simp [h]
  simp_rw [this]
  simp

lemma probDist_snd_eq_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.snd = P.map Prod.snd := by
  apply probDist_ext; intro b
  simp only [ProbDist.snd, ProbDist.map, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => by simp)

lemma probDist_prod_map {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (P₁ : ProbDist α₁) (P₂ : ProbDist α₂) (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) :
    (P₁.prod P₂).map (fun t => (f₁ t.1, f₂ t.2)) = (P₁.map f₁).prod (P₂.map f₂) := by
  apply probDist_ext; intro ⟨b₁, b₂⟩
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a₁ _ => ?_)
  by_cases h1 : f₁ a₁ = b₁
  · simp only [h1, ite_true, Prod.mk.injEq, true_and, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a₂ _ => ?_)
    split_ifs <;> ring
  · simp [h1]

lemma mutualInfo_map_left_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ γ) (P : ProbDist (α × β)) :
    mutualInfo (P.map (fun t => (e t.1, t.2))) = mutualInfo P := by
  unfold mutualInfo
  have hf : (P.map (fun t => (e t.1, t.2))).fst = P.fst.map e := by
    rw [probDist_map_pair_fst, probDist_fst_eq_map, map_comp_eq]; rfl
  have hs : (P.map (fun t => (e t.1, t.2))).snd = P.snd := by
    rw [probDist_map_pair_snd, ← probDist_snd_eq_map]
  have hjoint : P.map (fun t => (e t.1, t.2)) = P.map (Equiv.prodCongr e (Equiv.refl β)) := rfl
  rw [hf, hs, hjoint, shannonEntropy_map_equiv e,
    shannonEntropy_map_equiv (Equiv.prodCongr e (Equiv.refl β))]

lemma mutualInfo_prod_indep {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (Q₁ : ProbDist (α₁ × β₁)) (Q₂ : ProbDist (α₂ × β₂)) :
    mutualInfo ((Q₁.prod Q₂).map (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)))) =
      mutualInfo Q₁ + mutualInfo Q₂ := by
  let ePerm : (α₁ × β₁) × (α₂ × β₂) ≃ (α₁ × α₂) × (β₁ × β₂) :=
    { toFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
      invFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have h1 : ((Q₁.prod Q₂).map ePerm).fst = Q₁.fst.prod Q₂.fst := by
    change ((Q₁.prod Q₂).map (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)))).fst = _
    rw [probDist_map_pair_fst, probDist_prod_map, ← probDist_fst_eq_map, ← probDist_fst_eq_map]
  have h2 : ((Q₁.prod Q₂).map ePerm).snd = Q₁.snd.prod Q₂.snd := by
    change ((Q₁.prod Q₂).map (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)))).snd = _
    rw [probDist_map_pair_snd, probDist_prod_map, ← probDist_snd_eq_map, ← probDist_snd_eq_map]
  unfold mutualInfo
  change shannonEntropy ((Q₁.prod Q₂).map ePerm).fst +
    shannonEntropy ((Q₁.prod Q₂).map ePerm).snd -
    shannonEntropy ((Q₁.prod Q₂).map ePerm) = _
  rw [h1, h2, shannonEntropy_map_equiv ePerm, shannonEntropy_prod, shannonEntropy_prod,
    shannonEntropy_prod]
  ring

lemma mutualInfo_le_add_side {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × (β × γ))) :
    mutualInfo P ≤ mutualInfo (P.map (fun t => (t.1, t.2.1))) + shannonEntropy P.snd.snd := by
  set R := P.map (fun t => (t.1, t.2.1))
  have hRf : R.fst = P.fst := by rw [probDist_map_pair_fst, ← probDist_fst_eq_map]
  have hRs : R.snd = P.snd.fst := by
    rw [probDist_map_pair_snd, probDist_fst_eq_map, probDist_snd_eq_map, map_comp_eq]; rfl
  unfold mutualInfo
  have hsub := shannonEntropy_subadd P.snd
  have hproj : shannonEntropy R ≤ shannonEntropy P := shannonEntropy_map_le _ P
  rw [hRf, hRs]
  linarith

/-! ### Concatenation of `idsOutList` and `idsOut` -/

lemma idsOutList_append :
    ∀ (xs₁ xs₂ : List Bool) (es₁ es₂ : List Edit) (rs₁ rs₂ : List (Bool × Bool)),
      xs₁.length = es₁.length → xs₁.length = rs₁.length →
      idsOutList (xs₁ ++ xs₂) (es₁ ++ es₂) (rs₁ ++ rs₂) =
        idsOutList xs₁ es₁ rs₁ ++ idsOutList xs₂ es₂ rs₂
  | [], xs₂, [], es₂, [], rs₂, _, _ => by simp [idsOutList]
  | x :: xs₁, xs₂, e :: es₁, es₂, r :: rs₁, rs₂, h1, h2 => by
      simp only [List.cons_append, idsOutList, List.append_assoc]
      congr 1
      exact idsOutList_append xs₁ xs₂ es₁ es₂ rs₁ rs₂ (by simpa using h1) (by simpa using h2)
  | [], _, _ :: _, _, _, _, h1, _ => by simp at h1
  | _ :: _, _, [], _, _, _, h1, _ => by simp at h1
  | [], _, [], _, _ :: _, _, _, h2 => by simp at h2
  | _ :: _, _, _ :: _, _, [], _, _, h2 => by simp at h2

def splitFin {α : Type*} (m n : ℕ) (f : Fin (m + n) → α) : (Fin m → α) × (Fin n → α) :=
  (fun i => f (Fin.castAdd n i), fun j => f (Fin.natAdd m j))

def concatFin {α : Type*} (m n : ℕ) (p : (Fin m → α) × (Fin n → α)) : Fin (m + n) → α :=
  Fin.append p.1 p.2

def splitFinEquiv (α : Type*) (m n : ℕ) :
    (Fin (m + n) → α) ≃ (Fin m → α) × (Fin n → α) where
  toFun := splitFin m n
  invFun := concatFin m n
  left_inv f := by
    funext i
    simp only [concatFin, splitFin]
    refine Fin.addCases ?_ ?_ i
    · intro a; simp
    · intro b; simp
  right_inv p := by
    rcases p with ⟨f, g⟩
    ext i <;> simp [splitFin, concatFin]

lemma list_ofFn_eq_append_split {α : Type*} (m n : ℕ) (f : Fin (m + n) → α) :
    List.ofFn f = List.ofFn (splitFin m n f).1 ++ List.ofFn (splitFin m n f).2 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, splitFin]
    split_ifs with hi
    · rfl
    · congr 1
      ext
      simp only [Fin.natAdd_mk]
      omega

def concatOut {m n : ℕ} (y₁ : OutType m) (y₂ : OutType n) : OutType (m + n) :=
  ⟨⟨y₁.1.1 + y₂.1.1, by omega⟩, concatFin y₁.1.1 y₂.1.1 (y₁.2, y₂.2)⟩

lemma concatOut_toList {m n : ℕ} (y₁ : OutType m) (y₂ : OutType n) :
    List.ofFn (concatOut y₁ y₂).2 = List.ofFn y₁.2 ++ List.ofFn y₂.2 := by
  dsimp only [concatOut]
  rw [list_ofFn_eq_append_split]
  have h1 : splitFin y₁.1.1 y₂.1.1 (concatFin y₁.1.1 y₂.1.1 (y₁.2, y₂.2)) = (y₁.2, y₂.2) :=
    (splitFinEquiv Bool y₁.1.1 y₂.1.1).right_inv (y₁.2, y₂.2)
  rw [h1]

lemma idsOut_split {m n : ℕ} (x : Fin (m + n) → Bool) (e : Fin (m + n) → Edit)
    (r : Fin (m + n) → Bool × Bool) :
    idsOut x e r =
      concatOut (idsOut (splitFin m n x).1 (splitFin m n e).1 (splitFin m n r).1)
                (idsOut (splitFin m n x).2 (splitFin m n e).2 (splitFin m n r).2) := by
  apply outType_ext
  rw [idsOut_toList, concatOut_toList, idsOut_toList, idsOut_toList]
  rw [list_ofFn_eq_append_split m n x, list_ofFn_eq_append_split m n e,
    list_ofFn_eq_append_split m n r]
  exact idsOutList_append _ _ _ _ _ _ (by simp) (by simp)

/-- Channel law `W_{pd, pi}(· | x)` as a `ProbDist (OutType n)`. -/
noncomputable def idsChannelDist (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (x : Fin n → Bool) : ProbDist (OutType n) where
  pmf := fun y => idsProb pd pi (List.ofFn x) (List.ofFn y.2)
  nonneg := fun y => idsProb_nonneg hpd hpi hp _ _
  sum_one := idsProb_sum_one pd pi n x

/-- Product-channel transition factorization for `idsProb`. -/
lemma idsProb_concat_sum (pd pi : ℝ) (m n : ℕ) (x : Fin (m + n) → Bool) (y : OutType (m + n)) :
    idsProb pd pi (List.ofFn x) (List.ofFn y.2) =
      ∑ y12 : OutType m × OutType n,
        if concatOut y12.1 y12.2 = y then
          idsProb pd pi (List.ofFn (splitFin m n x).1) (List.ofFn y12.1.2) *
          idsProb pd pi (List.ofFn (splitFin m n x).2) (List.ofFn y12.2.2)
        else 0 := by
  rw [idsProb_eq_sum_edit_repl]
  let eE := splitFinEquiv Edit m n
  let eR := splitFinEquiv (Bool × Bool) m n
  rw [← eE.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [idsProb_eq_sum_edit_repl]
  have hRHS : (∑ y12 : OutType m × OutType n,
      if concatOut y12.1 y12.2 = y then
        (∑ e₁ : Fin m → Edit, (∏ i, editProb1 pd pi (e₁ i)) *
          ∑ r₁ : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
            (if idsOutList (List.ofFn (splitFin m n x).1) (List.ofFn e₁) (List.ofFn r₁) = List.ofFn y12.1.2 then 1 else 0)) *
        (∑ e₂ : Fin n → Edit, (∏ j, editProb1 pd pi (e₂ j)) *
          ∑ r₂ : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
            (if idsOutList (List.ofFn (splitFin m n x).2) (List.ofFn e₂) (List.ofFn r₂) = List.ofFn y12.2.2 then 1 else 0))
      else 0) =
      ∑ e₁ : Fin m → Edit, ∑ e₂ : Fin n → Edit,
        ((∏ i, editProb1 pd pi (e₁ i)) * (∏ j, editProb1 pd pi (e₂ j))) *
        ∑ r₁ : Fin m → Bool × Bool, ∑ r₂ : Fin n → Bool × Bool,
          (((1 : ℝ) / 4) ^ m * ((1 : ℝ) / 4) ^ n) *
          (if concatOut (idsOut (splitFin m n x).1 e₁ r₁) (idsOut (splitFin m n x).2 e₂ r₂) = y then 1 else 0) := by
    have hstep : ∀ y12 : OutType m × OutType n,
        (if concatOut y12.1 y12.2 = y then
          (∑ e₁ : Fin m → Edit, (∏ i, editProb1 pd pi (e₁ i)) *
            ∑ r₁ : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
              (if idsOutList (List.ofFn (splitFin m n x).1) (List.ofFn e₁) (List.ofFn r₁) = List.ofFn y12.1.2 then 1 else 0)) *
          (∑ e₂ : Fin n → Edit, (∏ j, editProb1 pd pi (e₂ j)) *
            ∑ r₂ : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
              (if idsOutList (List.ofFn (splitFin m n x).2) (List.ofFn e₂) (List.ofFn r₂) = List.ofFn y12.2.2 then 1 else 0))
        else 0) =
        ∑ e₁ : Fin m → Edit, ∑ e₂ : Fin n → Edit,
          ((∏ i, editProb1 pd pi (e₁ i)) * (∏ j, editProb1 pd pi (e₂ j))) *
          ∑ r₁ : Fin m → Bool × Bool, ∑ r₂ : Fin n → Bool × Bool,
            (((1 : ℝ) / 4) ^ m * ((1 : ℝ) / 4) ^ n) *
            (if y12 = (idsOut (splitFin m n x).1 e₁ r₁, idsOut (splitFin m n x).2 e₂ r₂) ∧ concatOut y12.1 y12.2 = y then 1 else 0) := by
      intro ⟨y₁, y₂⟩
      by_cases hcy : concatOut y₁ y₂ = y
      · simp only [hcy, ite_true, and_true]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun e₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e₂ _ => ?_)
        have hLHS : (∏ i, editProb1 pd pi (e₁ i)) *
            (∑ r₁ : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
              (if idsOutList (List.ofFn (splitFin m n x).1) (List.ofFn e₁) (List.ofFn r₁) = List.ofFn y₁.2 then 1 else 0)) *
            ((∏ j, editProb1 pd pi (e₂ j)) *
              (∑ r₂ : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
                (if idsOutList (List.ofFn (splitFin m n x).2) (List.ofFn e₂) (List.ofFn r₂) = List.ofFn y₂.2 then 1 else 0))) =
            ∑ r₁ : Fin m → Bool × Bool, ∑ r₂ : Fin n → Bool × Bool,
              ((∏ i, editProb1 pd pi (e₁ i)) * (∏ j, editProb1 pd pi (e₂ j))) *
              ((((1 : ℝ) / 4) ^ m * ((1 : ℝ) / 4) ^ n) *
                (if (y₁, y₂) = (idsOut (splitFin m n x).1 e₁ r₁, idsOut (splitFin m n x).2 e₂ r₂) then 1 else 0)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun r₁ _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r₂ _ => ?_)
          have hc1 : (idsOutList (List.ofFn (splitFin m n x).1) (List.ofFn e₁) (List.ofFn r₁) = List.ofFn y₁.2) ↔
              y₁ = idsOut (splitFin m n x).1 e₁ r₁ := by
            constructor
            · intro h; apply outType_ext; rw [idsOut_toList, h]
            · intro h; rw [h, idsOut_toList]
          have hc2 : (idsOutList (List.ofFn (splitFin m n x).2) (List.ofFn e₂) (List.ofFn r₂) = List.ofFn y₂.2) ↔
              y₂ = idsOut (splitFin m n x).2 e₂ r₂ := by
            constructor
            · intro h; apply outType_ext; rw [idsOut_toList, h]
            · intro h; rw [h, idsOut_toList]
          by_cases h1 : y₁ = idsOut (splitFin m n x).1 e₁ r₁ <;> by_cases h2 : y₂ = idsOut (splitFin m n x).2 e₂ r₂
          · simp [h1, h2, hc1.mpr h1, hc2.mpr h2]; ring
          · simp [h1, h2, mt hc2.mp h2]
          · simp [h1, h2, mt hc1.mp h1]
          · simp [h1, h2, mt hc1.mp h1]
        rw [hLHS]
        simp_rw [← Finset.mul_sum]
      · simp [hcy]
    trans (∑ y12 : OutType m × OutType n,
      ∑ e₁ : Fin m → Edit, ∑ e₂ : Fin n → Edit,
        ((∏ i, editProb1 pd pi (e₁ i)) * (∏ j, editProb1 pd pi (e₂ j))) *
        ∑ r₁ : Fin m → Bool × Bool, ∑ r₂ : Fin n → Bool × Bool,
          (((1 : ℝ) / 4) ^ m * ((1 : ℝ) / 4) ^ n) *
          (if y12 = (idsOut (splitFin m n x).1 e₁ r₁, idsOut (splitFin m n x).2 e₂ r₂) ∧ concatOut y12.1 y12.2 = y then 1 else 0))
    · exact Finset.sum_congr rfl (fun y12 _ => by convert hstep y12)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e₂ _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun r₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r₂ _ => ?_)
    rw [← Finset.mul_sum]
    congr 1
    have : ∀ y12 : OutType m × OutType n,
        (if y12 = (idsOut (splitFin m n x).1 e₁ r₁, idsOut (splitFin m n x).2 e₂ r₂) ∧ concatOut y12.1 y12.2 = y
          then (1 : ℝ) else 0) =
        if y12 = (idsOut (splitFin m n x).1 e₁ r₁, idsOut (splitFin m n x).2 e₂ r₂) then
          (if concatOut (idsOut (splitFin m n x).1 e₁ r₁) (idsOut (splitFin m n x).2 e₂ r₂) = y then 1 else 0)
        else 0 := by
      intro y12
      by_cases h : y12 = (idsOut (splitFin m n x).1 e₁ r₁, idsOut (splitFin m n x).2 e₂ r₂)
      · subst h; simp
      · simp [h]
    simp_rw [this]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hRHS]
  refine Finset.sum_congr rfl (fun e₁ _ => Finset.sum_congr rfl (fun e₂ _ => ?_))
  have hpe : (∏ i : Fin (m + n), editProb1 pd pi (eE.symm (e₁, e₂) i)) =
      (∏ i : Fin m, editProb1 pd pi (e₁ i)) * (∏ j : Fin n, editProb1 pd pi (e₂ j)) := by
    rw [Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl (fun i _ => ?_)
    · simp [eE, splitFinEquiv, concatFin]
    · simp [eE, splitFinEquiv, concatFin]
  rw [hpe]
  congr 1
  rw [← eR.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun r₁ _ => Finset.sum_congr rfl (fun r₂ _ => ?_))
  rw [pow_add]
  congr 1
  have hout : idsOut x (eE.symm (e₁, e₂)) (eR.symm (r₁, r₂)) =
      concatOut (idsOut (splitFin m n x).1 e₁ r₁) (idsOut (splitFin m n x).2 e₂ r₂) := by
    rw [idsOut_split]
    have h1 : splitFin m n (eE.symm (e₁, e₂)) = (e₁, e₂) := eE.right_inv (e₁, e₂)
    have h2 : splitFin m n (eR.symm (r₁, r₂)) = (r₁, r₂) := eR.right_inv (r₁, r₂)
    rw [h1, h2]
  have hcond : (idsOutList (List.ofFn x) (List.ofFn (eE.symm (e₁, e₂))) (List.ofFn (eR.symm (r₁, r₂))) = List.ofFn y.2) ↔
      concatOut (idsOut (splitFin m n x).1 e₁ r₁) (idsOut (splitFin m n x).2 e₂ r₂) = y := by
    rw [← hout, ← idsOut_toList]
    constructor
    · intro h; exact outType_ext h
    · intro h; rw [h]
  by_cases hc : concatOut (idsOut (splitFin m n x).1 e₁ r₁) (idsOut (splitFin m n x).2 e₂ r₂) = y
  · rw [if_pos (hcond.mpr hc), if_pos hc]
  · rw [if_neg (mt hcond.mp hc), if_neg hc]

/-! ### Subadditivity `J_{m+n} ≤ J_m + J_n` and Fekete's limit -/

private lemma condEntropy_channel_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : X → ProbDist Y) (R : ProbDist (X × Y))
    (hR : ∀ x y, R.pmf (x, y) = PX.pmf x * (W x).pmf y) :
    condEntropy (R.map Prod.swap) = ∑ x : X, PX.pmf x * shannonEntropy (W x) := by
  have hRfst : R.fst = PX := by
    apply probDist_ext; intro x
    simp only [ProbDist.fst, hR, ← Finset.mul_sum, (W x).sum_one, mul_one]
  unfold condEntropy
  rw [shannonEntropy_swap, snd_map_swap, hRfst]
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  have hrow : ∀ x : X,
      (∑ y : Y, negPLogP (R.pmf (x, y))) =
        negPLogP (PX.pmf x) + PX.pmf x * ∑ y : Y, negPLogP ((W x).pmf y) := by
    intro x
    by_cases hpx : PX.pmf x = 0
    · simp [hR, hpx, negPLogP_zero]
    · have hpx_pos : 0 < PX.pmf x := lt_of_le_of_ne (PX.nonneg x) (Ne.symm hpx)
      have hterm : ∀ y : Y,
          negPLogP (R.pmf (x, y)) =
            (W x).pmf y * negPLogP (PX.pmf x) + PX.pmf x * negPLogP ((W x).pmf y) := by
        intro y
        rw [hR]
        by_cases hwy : (W x).pmf y = 0
        · simp [hwy, negPLogP_zero]
        · have hwy_pos : 0 < (W x).pmf y := lt_of_le_of_ne ((W x).nonneg y) (Ne.symm hwy)
          have hmul : 0 < PX.pmf x * (W x).pmf y := mul_pos hpx_pos hwy_pos
          simp only [negPLogP, not_le.mpr hmul, not_le.mpr hpx_pos, not_le.mpr hwy_pos,
            ite_false, log2_mul_pos hpx_pos hwy_pos]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (W x).sum_one, one_mul,
        ← Finset.mul_sum]
  simp_rw [hrow, Finset.sum_add_distrib]
  ring

private lemma mutualInfo_eq_snd_sub_cond {X Y : Type*} [Fintype X] [Fintype Y]
    (R : ProbDist (X × Y)) :
    mutualInfo R = shannonEntropy R.snd - condEntropy (R.map Prod.swap) := by
  rw [← mutualInfo_swap R]
  unfold mutualInfo condEntropy
  rw [fst_map_swap, shannonEntropy_swap]
  ring

lemma mutualInfo_prod_channel_le {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (P : ProbDist (α₁ × α₂))
    (W₁ : α₁ → ProbDist β₁) (W₂ : α₂ → ProbDist β₂) :
    let Q : ProbDist ((α₁ × α₂) × (β₁ × β₂)) :=
      { pmf := fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ => P.pmf (x₁, x₂) * ((W₁ x₁).pmf y₁ * (W₂ x₂).pmf y₂)
        nonneg := fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ =>
          mul_nonneg (P.nonneg _) (mul_nonneg ((W₁ x₁).nonneg _) ((W₂ x₂).nonneg _))
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
            (W₂ _).sum_one, mul_one, (W₁ _).sum_one, mul_one]
          rw [← Fintype.sum_prod_type]
          exact P.sum_one }
    let Q₁ : ProbDist (α₁ × β₁) := Q.map (fun t => (t.1.1, t.2.1))
    let Q₂ : ProbDist (α₂ × β₂) := Q.map (fun t => (t.1.2, t.2.2))
    mutualInfo Q ≤ mutualInfo Q₁ + mutualInfo Q₂ := by
  intro Q Q₁ Q₂
  have hQ_snd : shannonEntropy Q.snd ≤ shannonEntropy Q₁.snd + shannonEntropy Q₂.snd := by
    have h1 : Q.snd.fst = Q₁.snd := by
      rw [probDist_map_pair_snd, probDist_fst_eq_map, probDist_snd_eq_map, map_comp_eq]; rfl
    have h2 : Q.snd.snd = Q₂.snd := by
      rw [probDist_map_pair_snd, probDist_snd_eq_map, probDist_snd_eq_map, map_comp_eq]; rfl
    rw [← h1, ← h2]
    exact shannonEntropy_subadd Q.snd
  have hQ_cond : condEntropy (Q.map Prod.swap) =
      ∑ x : α₁ × α₂, P.pmf x * (shannonEntropy (W₁ x.1) + shannonEntropy (W₂ x.2)) := by
    have h := condEntropy_channel_eq P (fun x : α₁ × α₂ => (W₁ x.1).prod (W₂ x.2)) Q
      (fun ⟨_, _⟩ ⟨_, _⟩ => rfl)
    rw [h]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [shannonEntropy_prod]
  have hQ₁_pmf : ∀ x₁ y₁, Q₁.pmf (x₁, y₁) = P.fst.pmf x₁ * (W₁ x₁).pmf y₁ := by
    intro x₁ y₁
    simp only [Q₁, ProbDist.map, ProbDist.fst, Q]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    have h1 : ∀ a₁ : α₁,
        (∑ a₂ : α₂, ∑ b₁ : β₁, ∑ b₂ : β₂,
          if (a₁, b₁) = (x₁, y₁) then P.pmf (a₁, a₂) * ((W₁ a₁).pmf b₁ * (W₂ a₂).pmf b₂) else 0) =
        if a₁ = x₁ then ∑ a₂ : α₂, P.pmf (x₁, a₂) * (W₁ x₁).pmf y₁ else 0 := by
      intro a₁
      by_cases ha : a₁ = x₁
      · subst ha
        simp only [ite_true, Prod.mk.injEq, true_and]
        refine Finset.sum_congr rfl (fun a₂ _ => ?_)
        have hb : ∀ b₁ : β₁,
            (∑ b₂ : β₂, if b₁ = y₁ then P.pmf (a₁, a₂) * ((W₁ a₁).pmf b₁ * (W₂ a₂).pmf b₂) else 0) =
            if b₁ = y₁ then P.pmf (a₁, a₂) * (W₁ a₁).pmf y₁ else 0 := by
          intro b₁
          by_cases hby : b₁ = y₁
          · subst hby
            simp only [ite_true, ← mul_assoc, ← Finset.mul_sum, (W₂ a₂).sum_one, mul_one]
          · simp [hby]
        simp_rw [hb]; simp
      · simp [ha]
    simp_rw [h1]; simp
  have hQ₂_pmf : ∀ x₂ y₂, Q₂.pmf (x₂, y₂) = P.snd.pmf x₂ * (W₂ x₂).pmf y₂ := by
    intro x₂ y₂
    simp only [Q₂, ProbDist.map, ProbDist.snd, Q]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a₁ _ => ?_)
    have h2 : ∀ a₂ : α₂,
        (∑ b₁ : β₁, ∑ b₂ : β₂,
          if (a₂, b₂) = (x₂, y₂) then P.pmf (a₁, a₂) * ((W₁ a₁).pmf b₁ * (W₂ a₂).pmf b₂) else 0) =
        if a₂ = x₂ then P.pmf (a₁, x₂) * (W₂ x₂).pmf y₂ else 0 := by
      intro a₂
      by_cases ha : a₂ = x₂
      · subst ha
        simp only [ite_true, Prod.mk.injEq, true_and]
        have hb : ∀ b₁ : β₁,
            (∑ b₂ : β₂, if b₂ = y₂ then P.pmf (a₁, a₂) * ((W₁ a₁).pmf b₁ * (W₂ a₂).pmf b₂) else 0) =
            P.pmf (a₁, a₂) * ((W₁ a₁).pmf b₁ * (W₂ a₂).pmf y₂) := by
          intro b₁; simp
        simp_rw [hb]
        have hpull : (∑ b₁ : β₁, P.pmf (a₁, a₂) * ((W₁ a₁).pmf b₁ * (W₂ a₂).pmf y₂)) =
            P.pmf (a₁, a₂) * (W₂ a₂).pmf y₂ * ∑ b₁ : β₁, (W₁ a₁).pmf b₁ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b₁ _ => by ring)
        rw [hpull, (W₁ a₁).sum_one, mul_one]
      · simp [ha]
    simp_rw [h2]; simp
  have hQ₁_cond := condEntropy_channel_eq P.fst W₁ Q₁ hQ₁_pmf
  have hQ₂_cond := condEntropy_channel_eq P.snd W₂ Q₂ hQ₂_pmf
  have hcond_eq : condEntropy (Q.map Prod.swap) =
      condEntropy (Q₁.map Prod.swap) + condEntropy (Q₂.map Prod.swap) := by
    rw [hQ_cond, hQ₁_cond, hQ₂_cond, Fintype.sum_prod_type]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [← Finset.sum_mul]; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      rw [← Finset.sum_mul]; rfl
  rw [mutualInfo_eq_snd_sub_cond Q, mutualInfo_eq_snd_sub_cond Q₁,
    mutualInfo_eq_snd_sub_cond Q₂, hcond_eq]
  linarith

/-- Subadditivity of maximized block mutual information: `J_{m + n} ≤ J_m + J_n`. -/
theorem idsMaxMI_subadd {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (m n : ℕ) :
    idsMaxMI pd pi (m + n) ≤ idsMaxMI pd pi m + idsMaxMI pd pi n := by
  apply csSup_le
  · exact ⟨_, ⟨ProbDist.uniform, rfl⟩⟩
  · rintro r ⟨P, rfl⟩
    rw [idsMI_eq_mutualInfo pd pi hpd hpi hp (m + n) P]
    let eX := splitFinEquiv Bool m n
    let P' : ProbDist ((Fin m → Bool) × (Fin n → Bool)) := P.map eX
    let W₁ := idsChannelDist pd pi hpd hpi hp m
    let W₂ := idsChannelDist pd pi hpd hpi hp n
    let Q : ProbDist (((Fin m → Bool) × (Fin n → Bool)) × (OutType m × OutType n)) :=
      { pmf := fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ => P'.pmf (x₁, x₂) * ((W₁ x₁).pmf y₁ * (W₂ x₂).pmf y₂)
        nonneg := fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ =>
          mul_nonneg (P'.nonneg _) (mul_nonneg ((W₁ x₁).nonneg _) ((W₂ x₂).nonneg _))
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
            (W₂ _).sum_one, mul_one, (W₁ _).sum_one, mul_one]
          rw [← Fintype.sum_prod_type]
          exact P'.sum_one }
    have hmap : idsXYDist pd pi hpd hpi hp (m + n) P =
        (Q.map (Prod.map id (fun y => concatOut y.1 y.2))).map (fun t => (eX.symm t.1, t.2)) := by
      apply probDist_ext; intro ⟨x, y⟩
      rw [idsXYDist_pmf, idsProb_concat_sum]
      simp only [ProbDist.map, Prod.map, id_eq, Q, P', W₁, W₂, idsChannelDist]
      rw [Fintype.sum_prod_type]
      have houter : ∀ x' : (Fin m → Bool) × (Fin n → Bool),
          (∑ y' : OutType (m + n),
            if (eX.symm x', y') = (x, y) then
              ∑ t : ((Fin m → Bool) × (Fin n → Bool)) × (OutType m × OutType n),
                if (t.1, concatOut t.2.1 t.2.2) = (x', y') then
                  (∑ a : Fin (m + n) → Bool, if eX a = t.1 then P.pmf a else 0) *
                    (idsProb pd pi (List.ofFn t.1.1) (List.ofFn t.2.1.2) *
                     idsProb pd pi (List.ofFn t.1.2) (List.ofFn t.2.2.2))
                else 0
            else 0) =
          if x' = eX x then
            P.pmf x * ∑ y12 : OutType m × OutType n,
              if concatOut y12.1 y12.2 = y then
                idsProb pd pi (List.ofFn (eX x).1) (List.ofFn y12.1.2) *
                idsProb pd pi (List.ofFn (eX x).2) (List.ofFn y12.2.2)
              else 0
          else 0 := by
        intro x'
        by_cases hx' : x' = eX x
        · subst hx'
          simp only [Equiv.symm_apply_apply, ite_true, Prod.mk.injEq, true_and, Finset.sum_ite_eq',
            Finset.mem_univ]
          rw [Fintype.sum_prod_type]
          have ht1 : ∀ a : (Fin m → Bool) × (Fin n → Bool),
              (∑ b : OutType m × OutType n,
                if (a, concatOut b.1 b.2) = (eX x, y) then
                  (∑ c : Fin (m + n) → Bool, if eX c = a then P.pmf c else 0) *
                    (idsProb pd pi (List.ofFn a.1) (List.ofFn b.1.2) *
                     idsProb pd pi (List.ofFn a.2) (List.ofFn b.2.2))
                else 0) =
              if a = eX x then
                P.pmf x * ∑ b : OutType m × OutType n,
                  if concatOut b.1 b.2 = y then
                    idsProb pd pi (List.ofFn (eX x).1) (List.ofFn b.1.2) *
                    idsProb pd pi (List.ofFn (eX x).2) (List.ofFn b.2.2)
                  else 0
              else 0 := by
            intro a
            by_cases ha : a = eX x
            · subst ha
              simp only [ite_true, Prod.mk.injEq, true_and]
              have hP : (∑ c : Fin (m + n) → Bool, if eX c = eX x then P.pmf c else 0) = P.pmf x := by
                simp only [eX.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              rw [hP, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              split_ifs <;> ring
            · simp [ha]
          trans (∑ a : (Fin m → Bool) × (Fin n → Bool),
            if a = eX x then
              P.pmf x * ∑ b : OutType m × OutType n,
                if concatOut b.1 b.2 = y then
                  idsProb pd pi (List.ofFn (eX x).1) (List.ofFn b.1.2) *
                  idsProb pd pi (List.ofFn (eX x).2) (List.ofFn b.2.2)
                else 0
            else 0)
          · exact Finset.sum_congr rfl (fun a _ => by convert ht1 a; simp)
          rw [Finset.sum_eq_single (eX x)]
          · simp only [ite_true]
          · intro b _ hb; simp only [hb, ite_false]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hne : eX.symm x' ≠ x := fun h => hx' (by rw [← h, Equiv.apply_symm_apply])
          simp [hx', hne]
      symm
      rw [Fintype.sum_prod_type]
      trans (∑ x' : (Fin m → Bool) × (Fin n → Bool),
        if x' = eX x then
          P.pmf x * ∑ y12 : OutType m × OutType n,
            if concatOut y12.1 y12.2 = y then
              idsProb pd pi (List.ofFn (eX x).1) (List.ofFn y12.1.2) *
              idsProb pd pi (List.ofFn (eX x).2) (List.ofFn y12.2.2)
            else 0
        else 0)
      · exact Finset.sum_congr rfl (fun x' _ => by convert houter x')
      · rw [Finset.sum_eq_single (eX x)]
        · simp only [ite_true]; rw [Fintype.sum_prod_type]; rfl
        · intro b _ hb; simp only [hb, ite_false]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmap, mutualInfo_map_left_equiv eX.symm]
    have hdp : mutualInfo (Q.map (Prod.map id (fun y => concatOut y.1 y.2))) ≤ mutualInfo Q :=
      mutualInfo_map_right_le Q (fun y => concatOut y.1 y.2)
    have hsub := mutualInfo_prod_channel_le P' W₁ W₂
    have hQ₁ : Q.map (fun t => (t.1.1, t.2.1)) = idsXYDist pd pi hpd hpi hp m P'.fst := by
      apply probDist_ext; intro ⟨x₁, y₁⟩
      rw [idsXYDist_pmf]
      simp only [ProbDist.map, ProbDist.fst, Q, W₁, W₂, idsChannelDist]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      have h1 : ∀ a₁ : Fin m → Bool,
          (∑ a₂ : Fin n → Bool, ∑ b₁ : OutType m, ∑ b₂ : OutType n,
            if (a₁, b₁) = (x₁, y₁) then
              P'.pmf (a₁, a₂) * (idsProb pd pi (List.ofFn a₁) (List.ofFn b₁.2) *
                idsProb pd pi (List.ofFn a₂) (List.ofFn b₂.2))
            else 0) =
          if a₁ = x₁ then ∑ a₂ : Fin n → Bool, P'.pmf (x₁, a₂) * idsProb pd pi (List.ofFn x₁) (List.ofFn y₁.2)
          else 0 := by
        intro a₁
        by_cases ha : a₁ = x₁
        · subst ha
          simp only [ite_true, Prod.mk.injEq, true_and]
          refine Finset.sum_congr rfl (fun a₂ _ => ?_)
          have hb : ∀ b₁ : OutType m,
              (∑ b₂ : OutType n, if b₁ = y₁ then
                P'.pmf (a₁, a₂) * (idsProb pd pi (List.ofFn a₁) (List.ofFn b₁.2) *
                  idsProb pd pi (List.ofFn a₂) (List.ofFn b₂.2))
                else 0) =
              if b₁ = y₁ then P'.pmf (a₁, a₂) * idsProb pd pi (List.ofFn a₁) (List.ofFn y₁.2) else 0 := by
            intro b₁
            by_cases hby : b₁ = y₁
            · subst hby
              simp only [ite_true, ← mul_assoc, ← Finset.mul_sum, idsProb_sum_one, mul_one]
            · simp [hby]
          simp_rw [hb]; simp
        · simp [ha]
      simp_rw [h1]; simp
    have hQ₂ : Q.map (fun t => (t.1.2, t.2.2)) = idsXYDist pd pi hpd hpi hp n P'.snd := by
      apply probDist_ext; intro ⟨x₂, y₂⟩
      rw [idsXYDist_pmf]
      simp only [ProbDist.map, ProbDist.snd, Q, W₁, W₂, idsChannelDist]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a₁ _ => ?_)
      have h2 : ∀ a₂ : Fin n → Bool,
          (∑ b₁ : OutType m, ∑ b₂ : OutType n,
            if (a₂, b₂) = (x₂, y₂) then
              P'.pmf (a₁, a₂) * (idsProb pd pi (List.ofFn a₁) (List.ofFn b₁.2) *
                idsProb pd pi (List.ofFn a₂) (List.ofFn b₂.2))
            else 0) =
          if a₂ = x₂ then P'.pmf (a₁, x₂) * idsProb pd pi (List.ofFn x₂) (List.ofFn y₂.2) else 0 := by
        intro a₂
        by_cases ha : a₂ = x₂
        · subst ha
          simp only [ite_true, Prod.mk.injEq, true_and]
          have hb : ∀ b₁ : OutType m,
              (∑ b₂ : OutType n, if b₂ = y₂ then
                P'.pmf (a₁, a₂) * (idsProb pd pi (List.ofFn a₁) (List.ofFn b₁.2) *
                  idsProb pd pi (List.ofFn a₂) (List.ofFn b₂.2))
                else 0) =
              P'.pmf (a₁, a₂) * (idsProb pd pi (List.ofFn a₁) (List.ofFn b₁.2) *
                idsProb pd pi (List.ofFn a₂) (List.ofFn y₂.2)) := by
            intro b₁; simp
          simp_rw [hb]
          have hpull : (∑ b₁ : OutType m, P'.pmf (a₁, a₂) *
              (idsProb pd pi (List.ofFn a₁) (List.ofFn b₁.2) *
                idsProb pd pi (List.ofFn a₂) (List.ofFn y₂.2))) =
              P'.pmf (a₁, a₂) * idsProb pd pi (List.ofFn a₂) (List.ofFn y₂.2) *
                ∑ b₁ : OutType m, idsProb pd pi (List.ofFn a₁) (List.ofFn b₁.2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b₁ _ => by ring)
          rw [hpull, idsProb_sum_one, mul_one]
        · simp [ha]
      simp_rw [h2]; simp
    have hm1 : mutualInfo (Q.map (fun t => (t.1.1, t.2.1))) ≤ idsMaxMI pd pi m := by
      rw [hQ₁, ← idsMI_eq_mutualInfo]; exact idsMI_le_idsMaxMI hpd hpi hp m P'.fst
    have hm2 : mutualInfo (Q.map (fun t => (t.1.2, t.2.2))) ≤ idsMaxMI pd pi n := by
      rw [hQ₂, ← idsMI_eq_mutualInfo]; exact idsMI_le_idsMaxMI hpd hpi hp n P'.snd
    linarith

/-- Fekete convergence: `J_n(p_d, p_i) / n → C_IDS(p_d, p_i)` as `n → ∞`. -/
theorem idsCapacity_eq_tendsto {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1) :
    Filter.Tendsto (fun n : ℕ => idsMaxMI pd pi n / (n : ℝ)) Filter.atTop
      (nhds (idsCapacity pd pi)) := by
  unfold idsCapacity
  exact fekete_subadditive_tendsto
    (fun m n _ _ => idsMaxMI_subadd hpd hpi hp m n)
    ⟨0, fun n _ => by
      simp only [zero_mul]
      exact le_trans (idsMI_nonneg hpd hpi hp n ProbDist.uniform)
        (idsMI_le_idsMaxMI hpd hpi hp n ProbDist.uniform)⟩

/-- Upper half of Lemma 1(1): `n * C_IDS(p_d, p_i) ≤ J_n(p_d, p_i)`. -/
theorem mul_idsCapacity_le_idsMaxMI {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) : (n : ℝ) * idsCapacity pd pi ≤ idsMaxMI pd pi n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [idsMaxMI_zero hpd hpi hp]
  · have hle : idsCapacity pd pi ≤ idsMaxMI pd pi n / (n : ℝ) := by
      unfold idsCapacity
      exact fekete_subadditive_inf_le
        ⟨0, fun k _ => by
          simp only [zero_mul]
          exact le_trans (idsMI_nonneg hpd hpi hp k ProbDist.uniform)
            (idsMI_le_idsMaxMI hpd hpi hp k ProbDist.uniform)⟩ hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have := (le_div_iff₀ hn_pos).mp hle
    linarith

/-! ### Output-length distribution `L` and block-boundary bracket (Lemma 1(1)) -/

/-- Output-length distribution `L = ∑ i, editLen (E_i)` on `Fin (2 * n + 1)`. -/
noncomputable def lengthDist (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) : ProbDist (Fin (2 * n + 1)) :=
  (editDist pd pi hpd hpi hp n).map (fun e =>
    ⟨∑ i : Fin n, editLen (e i), by
      have h : ∑ i : Fin n, editLen (e i) ≤ ∑ _i : Fin n, 2 :=
        Finset.sum_le_sum (fun i _ => by cases e i <;> decide)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
      omega⟩)

/-- Entropy `H(L)` of the output length `L = |Y|`. -/
noncomputable def lengthEntropy (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) : ℝ :=
  shannonEntropy (lengthDist pd pi hpd hpi hp n)

lemma lengthEntropy_le_log2 {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) : lengthEntropy pd pi hpd hpi hp n ≤ log2 (2 * (n : ℝ) + 1) := by
  unfold lengthEntropy
  have h := shannonEntropy_le_log2_card (lengthDist pd pi hpd hpi hp n)
  simpa [Fintype.card_fin] using h

lemma idsXYDist_snd_map_fst (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    (idsXYDist pd pi hpd hpi hp n P).snd.map Sigma.fst = lengthDist pd pi hpd hpi hp n := by
  apply probDist_ext
  intro k
  simp only [ProbDist.map, ProbDist.snd, idsXYDist, idsJointDist, ProbDist.prod, lengthDist]
  have h1 : ∀ y : OutType n,
      (∑ x : Fin n → Bool,
        ∑ t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool),
          if (t.1, idsOut t.1 t.2.1 t.2.2) = (x, y) then
            P.pmf t.1 * ((editDist pd pi hpd hpi hp n).pmf t.2.1 * (replDist n).pmf t.2.2)
          else 0) =
      ∑ t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool),
        if idsOut t.1 t.2.1 t.2.2 = y then
          P.pmf t.1 * ((editDist pd pi hpd hpi hp n).pmf t.2.1 * (replDist n).pmf t.2.2)
        else 0 := by
    intro y
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases hy : idsOut t.1 t.2.1 t.2.2 = y
    · simp [hy]
    · simp [hy]
  have h1_sum : (∑ y : OutType n, if y.1 = k then
      ∑ x : Fin n → Bool,
        ∑ t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool),
          if (t.1, idsOut t.1 t.2.1 t.2.2) = (x, y) then
            P.pmf t.1 * ((editDist pd pi hpd hpi hp n).pmf t.2.1 * (replDist n).pmf t.2.2)
          else 0
      else 0) =
      ∑ y : OutType n, if y.1 = k then
        ∑ t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool),
          if idsOut t.1 t.2.1 t.2.2 = y then
            P.pmf t.1 * ((editDist pd pi hpd hpi hp n).pmf t.2.1 * (replDist n).pmf t.2.2)
          else 0
      else 0 := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs
    · convert h1 y
    · rfl
  trans (∑ y : OutType n, if y.1 = k then
        ∑ t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool),
          if idsOut t.1 t.2.1 t.2.2 = y then
            P.pmf t.1 * ((editDist pd pi hpd hpi hp n).pmf t.2.1 * (replDist n).pmf t.2.2)
          else 0
      else 0)
  · convert h1_sum
  have h2 : (∑ y : OutType n, if y.1 = k then
      ∑ t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool),
        if idsOut t.1 t.2.1 t.2.2 = y then
          P.pmf t.1 * ((editDist pd pi hpd hpi hp n).pmf t.2.1 * (replDist n).pmf t.2.2)
        else 0
      else 0) =
      ∑ t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool),
        if (idsOut t.1 t.2.1 t.2.2).1 = k then
          P.pmf t.1 * ((editDist pd pi hpd hpi hp n).pmf t.2.1 * (replDist n).pmf t.2.2)
        else 0 := by
    have : ∀ y : OutType n,
        (if y.1 = k then
          ∑ t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool),
            if idsOut t.1 t.2.1 t.2.2 = y then
              P.pmf t.1 * ((editDist pd pi hpd hpi hp n).pmf t.2.1 * (replDist n).pmf t.2.2)
            else 0
          else 0) =
        ∑ t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool),
          if idsOut t.1 t.2.1 t.2.2 = y ∧ y.1 = k then
            P.pmf t.1 * ((editDist pd pi hpd hpi hp n).pmf t.2.1 * (replDist n).pmf t.2.2)
          else 0 := by
      intro y; by_cases hy : y.1 = k <;> simp [hy]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases hk : (idsOut t.1 t.2.1 t.2.2).1 = k
    · have : ∀ y : OutType n,
          (if idsOut t.1 t.2.1 t.2.2 = y ∧ y.1 = k then
            P.pmf t.1 * ((editDist pd pi hpd hpi hp n).pmf t.2.1 * (replDist n).pmf t.2.2)
            else 0) =
          if y = idsOut t.1 t.2.1 t.2.2 then
            P.pmf t.1 * ((editDist pd pi hpd hpi hp n).pmf t.2.1 * (replDist n).pmf t.2.2)
          else 0 := by
        intro y
        by_cases h : y = idsOut t.1 t.2.1 t.2.2
        · subst h; simp [hk]
        · simp [h, Ne.symm h]
      simp_rw [this]
      rw [Finset.sum_eq_single (idsOut t.1 t.2.1 t.2.2)]
      · simp only [ite_true, hk]
      · intro y _ hy; simp only [hy, ite_false]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have : ∀ y : OutType n, ¬(idsOut t.1 t.2.1 t.2.2 = y ∧ y.1 = k) := by
        intro y ⟨h1, h2⟩; exact hk (by rw [h1, h2])
      simp [this, hk]
  rw [h2, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hlen : ∀ (x : Fin n → Bool) (e : Fin n → Edit) (r : Fin n → Bool × Bool),
      ((idsOut x e r).1 = k) ↔ (∑ i : Fin n, editLen (e i) = k.1) := by
    intro x e r
    rw [Fin.ext_iff, idsOut_fst_val]
  have hcond : ∀ (x : Fin n → Bool) (e : Fin n → Edit) (r : Fin n → Bool × Bool),
      (if (idsOut x e r).1 = k then
        P.pmf x * ((editDist pd pi hpd hpi hp n).pmf e * (replDist n).pmf r) else 0) =
      P.pmf x * ((if ∑ i : Fin n, editLen (e i) = k.1 then (editDist pd pi hpd hpi hp n).pmf e else 0) *
        (replDist n).pmf r) := by
    intro x e r
    by_cases hc : ∑ i : Fin n, editLen (e i) = k.1
    · simp [hc, (hlen x e r).mpr hc]
    · simp [hc, mt (hlen x e r).mp hc]
  simp_rw [hcond, ← Finset.mul_sum, ← Finset.sum_mul, (replDist n).sum_one, mul_one,
    P.sum_one, one_mul]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases hc : ∑ i : Fin n, editLen (e i) = k.1
  · simp [hc, Fin.ext_iff]
  · simp [hc, Fin.ext_iff]

/-- One-step block concatenation lower bound:
    `I_{P₁}(X^m; Y) + I_{P₂}(X^n; Y) - H(L_m) ≤ I_{(P₁×P₂)}(X^{m+n}; Y)`. -/
lemma idsMI_concat_ge {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (m n : ℕ) (P₁ : ProbDist (Fin m → Bool)) (P₂ : ProbDist (Fin n → Bool)) :
    idsMI pd pi m P₁ + idsMI pd pi n P₂ - lengthEntropy pd pi hpd hpi hp m ≤
      idsMI pd pi (m + n) ((P₁.prod P₂).map (splitFinEquiv Bool m n).symm) := by
  let eX := splitFinEquiv Bool m n
  let P : ProbDist (Fin (m + n) → Bool) := (P₁.prod P₂).map eX.symm
  let Q₁ := idsXYDist pd pi hpd hpi hp m P₁
  let Q₂ := idsXYDist pd pi hpd hpi hp n P₂
  let Q : ProbDist (((Fin m → Bool) × (Fin n → Bool)) × (OutType m × OutType n)) :=
    (Q₁.prod Q₂).map (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)))
  have hMI_Q : mutualInfo Q = idsMI pd pi m P₁ + idsMI pd pi n P₂ := by
    rw [mutualInfo_prod_indep, ← idsMI_eq_mutualInfo, ← idsMI_eq_mutualInfo]
  have hrec : ∃ f : OutType (m + n) × Fin (2 * m + 1) → OutType m × OutType n,
      ∀ (y₁ : OutType m) (y₂ : OutType n), f (concatOut y₁ y₂, y₁.1) = (y₁, y₂) := by
    refine ⟨fun ⟨y, k⟩ =>
      let l := List.ofFn y.2
      let l₁ := l.take k.1
      let l₂ := l.drop k.1
      (⟨⟨l₁.length, by have h1 : l₁.length ≤ k.1 := List.length_take_le k.1 l; omega⟩,
        fun i => l₁.getD i.1 false⟩,
       ⟨⟨min l₂.length (2 * n), by omega⟩,
        fun i => l₂.getD i.1 false⟩), ?_⟩
    intro y₁ y₂
    have hl : List.ofFn (concatOut y₁ y₂).2 = List.ofFn y₁.2 ++ List.ofFn y₂.2 :=
      concatOut_toList y₁ y₂
    have ht : (List.ofFn (concatOut y₁ y₂).2).take y₁.1.1 = List.ofFn y₁.2 := by
      rw [hl, List.take_left' (by simp)]
    have hd : (List.ofFn (concatOut y₁ y₂).2).drop y₁.1.1 = List.ofFn y₂.2 := by
      rw [hl, List.drop_left' (by simp)]
    ext1
    · apply outType_ext
      apply List.ext_getElem
      · simp [ht]
      · intro i h1 h2
        simp only [List.getElem_ofFn, ht]
        have hi : i < (List.ofFn y₁.2).length := by simpa using h2
        simp [List.getD, List.getElem?_eq_getElem hi]
    · apply outType_ext
      have hlen2 : y₂.1.1 ≤ 2 * n := by omega
      apply List.ext_getElem
      · simp [hd, Nat.min_eq_left hlen2]
      · intro i h1 h2
        simp only [List.getElem_ofFn, hd]
        have hi : i < (List.ofFn y₂.2).length := by simpa using h2
        simp [List.getD, List.getElem?_eq_getElem hi]
  obtain ⟨f, hf⟩ := hrec
  let QYL : ProbDist (((Fin m → Bool) × (Fin n → Bool)) × (OutType (m + n) × Fin (2 * m + 1))) :=
    Q.map (fun t => (t.1, (concatOut t.2.1 t.2.2, t.2.1.1)))
  have hQ_from_QYL : Q = QYL.map (Prod.map id f) := by
    rw [map_comp_eq]
    have : (Prod.map id f ∘ fun t : ((Fin m → Bool) × (Fin n → Bool)) × (OutType m × OutType n) =>
        (t.1, (concatOut t.2.1 t.2.2, t.2.1.1))) = id := by
      funext ⟨x, ⟨y₁, y₂⟩⟩; simp [hf]
    rw [this, probDist_map_id]
  have hdp : mutualInfo Q ≤ mutualInfo QYL := by
    rw [hQ_from_QYL]
    exact mutualInfo_map_right_le QYL f
  have hchain := mutualInfo_le_add_side QYL
  have hL : QYL.snd.snd = lengthDist pd pi hpd hpi hp m := by
    rw [probDist_snd_eq_map, probDist_snd_eq_map, map_comp_eq, map_comp_eq, map_comp_eq]
    have hfst : (Q₁.prod Q₂).map (fun t => t.1.2.1) = Q₁.snd.map Sigma.fst := by
      rw [probDist_snd_eq_map, map_comp_eq]
      apply probDist_ext; intro k
      simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a₁ _ => Finset.sum_congr rfl (fun b₁ _ => ?_))
      by_cases hb : b₁.1 = k
      · simp only [hb, ite_true, Function.comp_apply]
        simp_rw [← Finset.mul_sum]
        rw [← Fintype.sum_prod_type, Q₂.sum_one, mul_one]
      · simp [hb]
    change (Q₁.prod Q₂).map (fun t => t.1.2.1) = _
    rw [hfst, idsXYDist_snd_map_fst]
  have hXY : (QYL.map (fun t => (t.1, t.2.1))).map (fun t => (eX.symm t.1, t.2)) =
      idsXYDist pd pi hpd hpi hp (m + n) P := by
    rw [map_comp_eq, map_comp_eq, map_comp_eq]
    apply probDist_ext; intro ⟨x, y⟩
    rw [idsXYDist_pmf, idsProb_concat_sum]
    simp only [ProbDist.map, ProbDist.prod, Q₁, Q₂, P, Function.comp_apply]
    simp only [eX.symm_apply_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, idsXYDist_pmf]
    have h1 : ∀ (a₁ : Fin m → Bool) (b₁ : OutType m) (a₂ : Fin n → Bool) (b₂ : OutType n),
        (if (eX.symm (a₁, a₂), concatOut b₁ b₂) = (x, y) then
          P₁.pmf a₁ * idsProb pd pi (List.ofFn a₁) (List.ofFn b₁.2) *
          (P₂.pmf a₂ * idsProb pd pi (List.ofFn a₂) (List.ofFn b₂.2))
        else 0) =
        if a₁ = (eX x).1 ∧ a₂ = (eX x).2 then
          if concatOut b₁ b₂ = y then
            P₁.pmf (eX x).1 * P₂.pmf (eX x).2 *
              (idsProb pd pi (List.ofFn (eX x).1) (List.ofFn b₁.2) *
               idsProb pd pi (List.ofFn (eX x).2) (List.ofFn b₂.2))
          else 0
        else 0 := by
      intro a₁ b₁ a₂ b₂
      have heq : (eX.symm (a₁, a₂) = x) ↔ (a₁ = (eX x).1 ∧ a₂ = (eX x).2) := by
        rw [eX.symm_apply_eq, Prod.ext_iff]
      by_cases ha : a₁ = (eX x).1 ∧ a₂ = (eX x).2
      · rcases ha with ⟨rfl, rfl⟩
        by_cases hc : concatOut b₁ b₂ = y
        · simp [heq.mpr ⟨rfl, rfl⟩, hc]; ring
        · simp [heq.mpr ⟨rfl, rfl⟩, hc]
      · simp [ha, mt heq.mp ha]
    simp_rw [h1]
    have h2 : ∀ (a₁ : Fin m → Bool),
        (∑ b₁ : OutType m, ∑ a₂ : Fin n → Bool, ∑ b₂ : OutType n,
          if a₁ = (eX x).1 ∧ a₂ = (eX x).2 then
            if concatOut b₁ b₂ = y then
              P₁.pmf (eX x).1 * P₂.pmf (eX x).2 *
                (idsProb pd pi (List.ofFn (eX x).1) (List.ofFn b₁.2) *
                 idsProb pd pi (List.ofFn (eX x).2) (List.ofFn b₂.2))
            else 0
          else 0) =
        if a₁ = (eX x).1 then
          ∑ b₁ : OutType m, ∑ b₂ : OutType n,
            if concatOut b₁ b₂ = y then
              P₁.pmf (eX x).1 * P₂.pmf (eX x).2 *
                (idsProb pd pi (List.ofFn (eX x).1) (List.ofFn b₁.2) *
                 idsProb pd pi (List.ofFn (eX x).2) (List.ofFn b₂.2))
            else 0
        else 0 := by
      intro a₁
      by_cases ha1 : a₁ = (eX x).1
      · subst ha1
        simp only [true_and, ite_true]
        refine Finset.sum_congr rfl (fun b₁ _ => ?_)
        have : ∀ a₂ : Fin n → Bool,
            (∑ b₂ : OutType n, if a₂ = (eX x).2 then
              if concatOut b₁ b₂ = y then
                P₁.pmf (eX x).1 * P₂.pmf (eX x).2 *
                  (idsProb pd pi (List.ofFn (eX x).1) (List.ofFn b₁.2) *
                   idsProb pd pi (List.ofFn (eX x).2) (List.ofFn b₂.2))
              else 0
            else 0) =
            if a₂ = (eX x).2 then
              ∑ b₂ : OutType n, if concatOut b₁ b₂ = y then
                P₁.pmf (eX x).1 * P₂.pmf (eX x).2 *
                  (idsProb pd pi (List.ofFn (eX x).1) (List.ofFn b₁.2) *
                   idsProb pd pi (List.ofFn (eX x).2) (List.ofFn b₂.2))
              else 0
            else 0 := by
          intro a₂; by_cases ha2 : a₂ = (eX x).2
          · subst ha2; simp
          · simp [ha2]
        simp_rw [this]; simp
      · simp [ha1]
    simp_rw [h2]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl (fun b₁ _ => Finset.sum_congr rfl (fun b₂ _ => ?_))
    split_ifs <;> [rfl; ring]
  have hMI_P : mutualInfo (QYL.map (fun t => (t.1, t.2.1))) = idsMI pd pi (m + n) P := by
    rw [← mutualInfo_map_left_equiv eX.symm, hXY, ← idsMI_eq_mutualInfo]
  rw [hL, hMI_P] at hchain
  unfold lengthEntropy
  linarith

private lemma idsMI_cast (pd pi : ℝ) {m n : ℕ} (h : m = n) (P : ProbDist (Fin m → Bool)) :
    idsMI pd pi n (P.map (fun f i => f (Fin.cast h.symm i))) = idsMI pd pi m P := by
  subst h
  have : (fun (f : Fin m → Bool) (i : Fin m) => f (Fin.cast rfl i)) = id := rfl
  rw [this, probDist_map_id]

/-- Helper carrying the explicit `r`-block product input distribution. -/
lemma exists_block_input_ge {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    ∀ r : ℕ, ∃ Q : ProbDist (Fin (r * n) → Bool),
      (r : ℝ) * (idsMI pd pi n P - lengthEntropy pd pi hpd hpi hp n) ≤ idsMI pd pi (r * n) Q
  | 0 => ⟨ProbDist.uniform, by
      simp only [Nat.cast_zero, zero_mul]
      exact idsMI_nonneg hpd hpi hp (0 * n) ProbDist.uniform⟩
  | r + 1 => by
      obtain ⟨Q, hQ⟩ := exists_block_input_ge hpd hpi hp n P r
      have hstep := idsMI_concat_ge hpd hpi hp n (r * n) P Q
      have heq : n + r * n = (r + 1) * n := by ring
      refine ⟨((P.prod Q).map (splitFinEquiv Bool n (r * n)).symm).map
        (fun f i => f (Fin.cast heq.symm i)), ?_⟩
      rw [idsMI_cast pd pi heq]
      push_cast
      linarith

/-- Lower half of Lemma 1(1) for any input law `P`:
    `(I_P(X^n; Y) - H(L)) / n ≤ C_IDS(p_d, p_i)` for `n ≥ 1`. -/
theorem idsCapacity_ge_div_sub_lengthEntropy {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi)
    (hp : pd + pi ≤ 1) {n : ℕ} (hn : 0 < n) (P : ProbDist (Fin n → Bool)) :
    (idsMI pd pi n P - lengthEntropy pd pi hpd hpi hp n) / (n : ℝ) ≤ idsCapacity pd pi := by
  have htend := idsCapacity_eq_tendsto hpd hpi hp
  have hsub : Filter.Tendsto (fun r : ℕ => idsMaxMI pd pi (r * n) / ((r * n : ℕ) : ℝ))
      Filter.atTop (nhds (idsCapacity pd pi)) :=
    htend.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => Nat.mul_le_mul_right n hab)
      (fun b => ⟨b, Nat.le_mul_of_pos_right b hn⟩))
  refine ge_of_tendsto hsub ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with r hr
  obtain ⟨Q, hQ⟩ := exists_block_input_ge hpd hpi hp n P r
  have hle : (r : ℝ) * (idsMI pd pi n P - lengthEntropy pd pi hpd hpi hp n) ≤
      idsMaxMI pd pi (r * n) := le_trans hQ (idsMI_le_idsMaxMI hpd hpi hp (r * n) Q)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrn_pos : (0 : ℝ) < ((r * n : ℕ) : ℝ) := by push_cast; exact mul_pos hr_pos hn_pos
  rw [div_le_div_iff₀ hn_pos hrn_pos]
  push_cast
  nlinarith

/-- Full Lemma 1(1) block-boundary bracket:
    `J_n(p_d, p_i) - H(L) ≤ n * C_IDS(p_d, p_i) ≤ J_n(p_d, p_i)`. -/
theorem idsMaxMI_sub_lengthEntropy_le {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi)
    (hp : pd + pi ≤ 1) (n : ℕ) :
    idsMaxMI pd pi n - lengthEntropy pd pi hpd hpi hp n ≤ (n : ℝ) * idsCapacity pd pi ∧
      (n : ℝ) * idsCapacity pd pi ≤ idsMaxMI pd pi n := by
  refine ⟨?_, mul_idsCapacity_le_idsMaxMI hpd hpi hp n⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hH : 0 ≤ lengthEntropy pd pi hpd hpi hp 0 := shannonEntropy_nonneg _
    simp [idsMaxMI_zero hpd hpi hp]; linarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsup : idsMaxMI pd pi n ≤ (n : ℝ) * idsCapacity pd pi + lengthEntropy pd pi hpd hpi hp n := by
      apply csSup_le
      · exact ⟨_, ⟨ProbDist.uniform, rfl⟩⟩
      · rintro m ⟨P, rfl⟩
        have h := idsCapacity_ge_div_sub_lengthEntropy hpd hpi hp hn P
        have := (div_le_iff₀ hn_pos).mp h
        linarith
    linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
