import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart3a

/-!
# Theorem 4 (Part 3b1): Uniform Backward Markov Chain for Upper Endpoint

Provides:
1. `exists_sorted_grid`: sorts a finite list of points in `[0, L]` into a strictly increasing grid.
2. `build_upper_chain`: constructs a `NestedChain P s` with uniform stage alphabet `Ustar ⊕ X`
   achieving prescribed mutual informations `I(U_r; X) = τ r` and `I(U_{r*}; Y) = I(U*; Y)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 1. Sorting a Finite Set of Points in `[0, L]` -/

/-- Given a finite list of points `pts : List ℝ` in `[0, L]`, produce a strictly increasing
    grid `0 = τ_0 < τ_1 < ... < τ_{s+1} = L` with `s ≤ pts.length` containing `0, L` and
    every element of `pts` (provided `0 < L`). -/
lemma exists_sorted_grid {L : ℝ} (hL : 0 < L) (pts : List ℝ)
    (hpts : ∀ x ∈ pts, x ∈ Set.Icc (0 : ℝ) L) :
    ∃ (s : ℕ) (τ : Fin (s + 2) → ℝ),
      s ≤ pts.length ∧ τ 0 = 0 ∧ τ (Fin.last (s + 1)) = L ∧ StrictMono τ ∧
      (∀ x ∈ pts, ∃ r : Fin (s + 2), τ r = x) := by
  classical
  let S : Finset ℝ := ({0, L} : Finset ℝ) ∪ pts.toFinset
  have h0S : (0 : ℝ) ∈ S := by simp [S]
  have hLS : L ∈ S := by simp [S]
  have hS_card : 2 ≤ S.card := by
    have hsub : ({0, L} : Finset ℝ) ⊆ S := Finset.subset_union_left
    calc 2 = ({0, L} : Finset ℝ).card := by rw [Finset.card_pair hL.ne]
      _ ≤ S.card := Finset.card_le_card hsub
  have hS_le : S.card ≤ pts.length + 2 := by
    calc S.card ≤ ({0, L} : Finset ℝ).card + pts.toFinset.card := Finset.card_union_le _ _
      _ = 2 + pts.toFinset.card := by rw [Finset.card_pair hL.ne]
      _ ≤ 2 + pts.length := by linarith [List.toFinset_card_le pts]
      _ = pts.length + 2 := by omega
  let s := S.card - 2
  have hs_eq : S.card = s + 2 := by omega
  let emb := S.orderEmbOfFin hs_eq
  refine ⟨s, emb, by omega, ?_, ?_, emb.strictMono, ?_⟩
  · have hmem : emb 0 ∈ S := Finset.orderEmbOfFin_mem S hs_eq 0
    have hge : 0 ≤ emb 0 := by
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hmem
      rcases hmem with (h0 | hL') | hx
      · rw [h0]
      · rw [hL']; exact hL.le
      · exact (hpts _ hx).1
    have hle : emb 0 ≤ 0 := by
      have : 0 ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact h0S
      rcases this with ⟨r, hr⟩
      rw [← hr]; exact emb.monotone (Fin.zero_le r)
    exact le_antisymm hle hge
  · have hmem : emb (Fin.last (s + 1)) ∈ S := Finset.orderEmbOfFin_mem S hs_eq _
    have hle : emb (Fin.last (s + 1)) ≤ L := by
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hmem
      rcases hmem with (h0 | hL') | hx
      · rw [h0]; exact hL.le
      · rw [hL']
      · exact (hpts _ hx).2
    have hge : L ≤ emb (Fin.last (s + 1)) := by
      have : L ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hLS
      rcases this with ⟨r, hr⟩
      rw [← hr]; exact emb.monotone (Fin.le_last r)
    exact le_antisymm hle hge
  · intro x hx
    have hxS : x ∈ S := Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
    have : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxS
    exact this

/-! ### 2. Generic Backward Markov Chain on a Fixed Alphabet `α` -/

private lemma backwardChain_sum_one {α : Type} [Fintype α] :
    ∀ (n : ℕ) (K : Fin n → Channel α α) (top : α),
      ∑ u : Fin n → α, ∏ r : Fin n,
        (K r (if h : r.1 + 1 < n then u ⟨r.1 + 1, h⟩ else top)).pmf (u r) = 1
  | 0, _, _ => by
      haveI : Unique (Fin 0 → α) := inferInstance
      simp
  | n + 1, K, top => by
      let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
        (Fin.consEquiv (fun _ : Fin (n + 1) => α))
      rw [← Fintype.sum_equiv e (fun p => ∏ r : Fin (n + 1),
        (K r (if h : r.1 + 1 < n + 1 then e p ⟨r.1 + 1, h⟩ else top)).pmf (e p r)) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hterm : ∀ (v : Fin n → α),
          ∑ a : α, ∏ r : Fin (n + 1),
            (K r (if h : r.1 + 1 < n + 1 then e (a, v) ⟨r.1 + 1, h⟩ else top)).pmf (e (a, v) r) =
          ∏ r : Fin n, (K r.succ (if h : r.1 + 1 < n then v ⟨r.1 + 1, h⟩ else top)).pmf (v r) := fun v => by
        have hfac : ∀ a : α,
            ∏ r : Fin (n + 1),
              (K r (if h : r.1 + 1 < n + 1 then e (a, v) ⟨r.1 + 1, h⟩ else top)).pmf (e (a, v) r) =
            (K 0 (if h : 1 < n + 1 then e (a, v) ⟨1, h⟩ else top)).pmf a *
            ∏ r : Fin n, (K r.succ (if h : r.1 + 1 < n then v ⟨r.1 + 1, h⟩ else top)).pmf (v r) := fun a => by
          rw [Fin.prod_univ_succ]
          refine congrArg₂ (· * ·) ?_ ?_
          · simp [e]
          · refine Finset.prod_congr rfl fun r _ => ?_
            have hr : e (a, v) r.succ = v r := by simp [e]
            rw [hr]
            by_cases h : r.1 + 1 < n
            · have h' : r.succ.1 + 1 < n + 1 := by simp; omega
              rw [dif_pos h', dif_pos h]
              have hidx : (⟨r.succ.1 + 1, h'⟩ : Fin (n + 1)) = (⟨r.1 + 1, h⟩ : Fin n).succ := by ext; simp
              rw [hidx]; dsimp only [e, Fin.consEquiv, Equiv.coe_fn_mk]; rw [Fin.cons_succ]
            · have h' : ¬(r.succ.1 + 1 < n + 1) := by simp; omega
              rw [dif_neg h', dif_neg h]
        have htop0 : ∀ a : α,
            (if h : 1 < n + 1 then e (a, v) ⟨1, h⟩ else top) =
            (if h : 0 < n then v ⟨0, h⟩ else top) := fun a => by
          by_cases h : 0 < n
          · have h' : 1 < n + 1 := by omega
            rw [dif_pos h', dif_pos h]
            have hidx : (⟨1, h'⟩ : Fin (n + 1)) = (⟨0, h⟩ : Fin n).succ := by ext; simp
            rw [hidx]; dsimp only [e, Fin.consEquiv, Equiv.coe_fn_mk]; rw [Fin.cons_succ]
          · have h' : ¬(1 < n + 1) := by omega
            rw [dif_neg h', dif_neg h]
        simp_rw [hfac, htop0, ← Finset.sum_mul, (K 0 _).sum_one, one_mul]
      simp_rw [hterm]
      exact backwardChain_sum_one n (fun r => K r.succ) top

private def backwardChainChannel {X α : Type} [Fintype X] [Fintype α]
    (s : ℕ) (init : X → α) (K : Fin s → Channel α α) : Channel X (Fin s → α) :=
  fun x =>
    { pmf := fun u => ∏ r : Fin s,
        (K r (if h : r.1 + 1 < s then u ⟨r.1 + 1, h⟩ else init x)).pmf (u r)
      nonneg := fun u => Finset.prod_nonneg fun r _ => (K r _).nonneg _
      sum_one := backwardChain_sum_one s K (init x) }

private lemma backwardChain_markovStep {X Ω α : Type} [Fintype X] [Fintype Ω] [Fintype α]
    (P : ProbDist (X × Ω)) (s : ℕ) (init : X → α) (K : Fin s → Channel α α) (r : Fin s) :
    IsMarkovChain ((coupleAux P (backwardChainChannel s init K)).map (fun t =>
      (fun i : {i : Fin s // i.1 < r.1} => t.1 i.1, t.1 r,
       ((fun i : {i : Fin s // r.1 < i.1} => t.1 i.1), t.2.1)))) := by
  classical
  let ePre : Fin r.1 ≃ {i : Fin s // i.1 < r.1} :=
    { toFun := fun i => ⟨⟨i.1, by omega⟩, i.2⟩
      invFun := fun i => ⟨i.1.1, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let KpreRaw : Channel α (Fin r.1 → α) :=
    backwardChainChannel r.1 id (fun i => K ⟨i.1, by omega⟩)
  let Kpre : Channel α (∀ i : {i : Fin s // i.1 < r.1}, α) :=
    fun a => (KpreRaw a).map (fun f i => f (ePre.symm i))
  let Dmid : ProbDist (α × ((∀ i : {i : Fin s // r.1 < i.1}, α) × X)) :=
    (coupleAux P (backwardChainChannel s init K)).map (fun t =>
      (t.1 r, ((fun i : {i : Fin s // r.1 < i.1} => t.1 i.1), t.2.1)))
  -- Split `Fin s → α` into `(pre, ur, suf)`.
  let splitEquiv :
      (Fin s → α) ≃ (∀ i : {i : Fin s // i.1 < r.1}, α) × α × (∀ i : {i : Fin s // r.1 < i.1}, α) :=
    { toFun := fun u => (fun i => u i.1, u r, fun i => u i.1)
      invFun := fun p i =>
        if h1 : i.1 < r.1 then p.1 ⟨i, h1⟩
        else if h2 : r.1 < i.1 then p.2.2 ⟨i, h2⟩
        else p.2.1
      left_inv := fun u => funext fun i => by
        by_cases h1 : i.1 < r.1
        · simp [h1]
        · by_cases h2 : r.1 < i.1
          · simp [h1, h2]
          · simp [h1, h2, show i = r by ext; omega]
      right_inv := fun ⟨pre, ur, suf⟩ => by
        refine Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (Prod.ext ?_ (funext fun ⟨i, hi⟩ => ?_))
        · simp
        · simp [show ¬(i.1 < r.1) by omega, hi] }
  have hfactor : ∀ (u : Fin s → α) (x : X),
      (backwardChainChannel s init K x).pmf u =
      (Kpre (u r)).pmf (fun i => u i.1) *
      ∏ i ∈ (Finset.univ.filter (fun i : Fin s => ¬(i.1 < r.1))),
        (K i (if h : i.1 + 1 < s then u ⟨i.1 + 1, h⟩ else init x)).pmf (u i) := fun u x => by
    dsimp only [backwardChainChannel]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin s => i.1 < r.1)]
    congr 1
    dsimp only [Kpre, ProbDist.map, KpreRaw, backwardChainChannel]
    rw [Finset.sum_eq_single (fun i : Fin r.1 => u ⟨i.1, by omega⟩)]
    · rw [if_pos (funext fun ⟨i, hi⟩ => congrArg u (Fin.ext rfl))]
      refine (Finset.prod_bij (fun (i : Fin r.1) _ => (⟨i.1, by omega⟩ : Fin s))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun i₁ _ i₂ _ h => by ext; simpa using congrArg Fin.val h)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by
          by_cases h : i.1 + 1 < r.1
          · have h' : i.1 + 1 < s := by omega
            rw [dif_pos h, dif_pos h']
          · have h' : i.1 + 1 < s := by omega
            rw [dif_neg h, dif_pos h']
            have hr : (⟨i.1 + 1, h'⟩ : Fin s) = r := by ext; dsimp; omega
            rw [hr]; rfl)).symm
    · intro f _ hne
      rw [if_neg]; intro h; apply hne; funext i
      have := congrFun h (ePre i); simpa [ePre] using this
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmap_eq :
      (coupleAux P (backwardChainChannel s init K)).map (fun t =>
        (fun i : {i : Fin s // i.1 < r.1} => t.1 i.1, t.1 r,
         ((fun i : {i : Fin s // r.1 < i.1} => t.1 i.1), t.2.1))) =
      coupleAux Dmid Kpre := by
    apply ProbDist.ext_pmf
    funext ⟨pre, ur, suf, x⟩
    dsimp only [ProbDist.map, coupleAux, Dmid]
    -- Evaluate LHS by summing over (u, x', ω) using splitEquiv
    have hlhs :
        ∑ t : (Fin s → α) × X × Ω,
          (if (fun i : {i : Fin s // i.1 < r.1} => t.1 i.1, t.1 r,
                (fun i : {i : Fin s // r.1 < i.1} => t.1 i.1, t.2.1)) = (pre, ur, suf, x)
           then P.pmf (t.2.1, t.2.2) * (backwardChainChannel s init K t.2.1).pmf t.1 else 0) =
        (Kpre ur).pmf pre *
          (∑ ω : Ω, P.pmf (x, ω) *
            ∏ i ∈ (Finset.univ.filter (fun i : Fin s => ¬(i.1 < r.1))),
              (K i (if h : i.1 + 1 < s then splitEquiv.symm (pre, ur, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
                (splitEquiv.symm (pre, ur, suf) i)) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (splitEquiv.symm (pre, ur, suf))]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          have h1 : (fun i : {i : Fin s // i.1 < r.1} => splitEquiv.symm (pre, ur, suf) i.1,
              splitEquiv.symm (pre, ur, suf) r,
              fun i : {i : Fin s // r.1 < i.1} => splitEquiv.symm (pre, ur, suf) i.1) = (pre, ur, suf) :=
            splitEquiv.apply_symm_apply (pre, ur, suf)
          have hpre : (fun i : {i : Fin s // i.1 < r.1} => splitEquiv.symm (pre, ur, suf) i.1) = pre :=
            congrArg Prod.fst h1
          have hur : splitEquiv.symm (pre, ur, suf) r = ur := congrArg (fun p => p.2.1) h1
          have hsuf : (fun i : {i : Fin s // r.1 < i.1} => splitEquiv.symm (pre, ur, suf) i.1) = suf :=
            congrArg (fun p => p.2.2) h1
          have hsp : (fun i : {i : Fin s // i.1 < r.1} => splitEquiv.symm (pre, ur, suf) i.1,
              splitEquiv.symm (pre, ur, suf) r,
              (fun i : {i : Fin s // r.1 < i.1} => splitEquiv.symm (pre, ur, suf) i.1, x)) =
              (pre, ur, suf, x) := Prod.ext hpre (Prod.ext hur (Prod.ext hsuf rfl))
          dsimp only []
          rw [if_pos hsp, hfactor, hur, hpre]; ring
        · intro x' _ hne; exact Finset.sum_eq_zero fun ω _ => by
            rw [if_neg]; intro h; exact hne (congrArg (fun p => p.2.2.2) h)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hne; exact Finset.sum_eq_zero fun xω _ => by
          dsimp only []
          rw [if_neg]; intro h; apply hne
          apply splitEquiv.injective
          rw [splitEquiv.apply_symm_apply]
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Note that the suffix product does NOT depend on `pre`!
    have hsuf_indep : ∀ pre' : ∀ i : {i : Fin s // i.1 < r.1}, α,
        ∏ i ∈ (Finset.univ.filter (fun i : Fin s => ¬(i.1 < r.1))),
          (K i (if h : i.1 + 1 < s then splitEquiv.symm (pre', ur, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
            (splitEquiv.symm (pre', ur, suf) i) =
        ∏ i ∈ (Finset.univ.filter (fun i : Fin s => ¬(i.1 < r.1))),
          (K i (if h : i.1 + 1 < s then splitEquiv.symm (pre, ur, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
            (splitEquiv.symm (pre, ur, suf) i) := fun pre' => by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hval : ∀ j : Fin s, ¬(j.1 < r.1) →
          splitEquiv.symm (pre', ur, suf) j = splitEquiv.symm (pre, ur, suf) j := fun j hj => by
        change (if h1 : j.1 < r.1 then pre' ⟨j, h1⟩ else if h2 : r.1 < j.1 then suf ⟨j, h2⟩ else ur) =
               (if h1 : j.1 < r.1 then pre ⟨j, h1⟩ else if h2 : r.1 < j.1 then suf ⟨j, h2⟩ else ur)
        rw [dif_neg hj, dif_neg hj]
      rw [hval i hi]
      by_cases h : i.1 + 1 < s
      · rw [dif_pos h, dif_pos h, hval ⟨i.1 + 1, h⟩ (by dsimp; omega)]
      · rw [dif_neg h, dif_neg h]
    -- Evaluate RHS: Dmid.pmf (ur, suf, x) * (Kpre ur).pmf pre
    have hrhs :
        (∑ t : (Fin s → α) × X × Ω,
          if (t.1 r, (fun i : {i : Fin s // r.1 < i.1} => t.1 i.1, t.2.1)) = (ur, suf, x)
          then P.pmf (t.2.1, t.2.2) * (backwardChainChannel s init K t.2.1).pmf t.1 else 0) =
        ∑ ω : Ω, P.pmf (x, ω) *
          ∏ i ∈ (Finset.univ.filter (fun i : Fin s => ¬(i.1 < r.1))),
            (K i (if h : i.1 + 1 < s then splitEquiv.symm (pre, ur, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
              (splitEquiv.symm (pre, ur, suf) i) := by
      rw [Fintype.sum_prod_type]
      rw [← Fintype.sum_equiv splitEquiv.symm (fun q =>
        ∑ xω : X × Ω,
          if (splitEquiv.symm q r, (fun i : {i : Fin s // r.1 < i.1} => splitEquiv.symm q i.1, xω.1)) = (ur, suf, x)
          then P.pmf (xω.1, xω.2) * (backwardChainChannel s init K xω.1).pmf (splitEquiv.symm q) else 0) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ pre' : ∀ i : {i : Fin s // i.1 < r.1}, α,
          ∑ p : α × (∀ i : {i : Fin s // r.1 < i.1}, α),
            ∑ xω : X × Ω,
              (if (splitEquiv.symm (pre', p) r, (fun i : {i : Fin s // r.1 < i.1} => splitEquiv.symm (pre', p) i.1, xω.1)) = (ur, suf, x)
               then P.pmf (xω.1, xω.2) * (backwardChainChannel s init K xω.1).pmf (splitEquiv.symm (pre', p)) else 0) =
          (Kpre ur).pmf pre' *
            (∑ ω : Ω, P.pmf (x, ω) *
              ∏ i ∈ (Finset.univ.filter (fun i : Fin s => ¬(i.1 < r.1))),
                (K i (if h : i.1 + 1 < s then splitEquiv.symm (pre, ur, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
                  (splitEquiv.symm (pre, ur, suf) i)) := fun pre' => by
        rw [Finset.sum_eq_single (ur, suf)]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            have h1 : (fun i : {i : Fin s // i.1 < r.1} => splitEquiv.symm (pre', ur, suf) i.1,
                splitEquiv.symm (pre', ur, suf) r,
                fun i : {i : Fin s // r.1 < i.1} => splitEquiv.symm (pre', ur, suf) i.1) = (pre', ur, suf) :=
              splitEquiv.apply_symm_apply (pre', ur, suf)
            have hur : splitEquiv.symm (pre', ur, suf) r = ur := congrArg (fun p => p.2.1) h1
            have hsuf : (fun i : {i : Fin s // r.1 < i.1} => splitEquiv.symm (pre', ur, suf) i.1) = suf :=
              congrArg (fun p => p.2.2) h1
            have hpre : (fun i : {i : Fin s // i.1 < r.1} => splitEquiv.symm (pre', ur, suf) i.1) = pre' :=
              congrArg Prod.fst h1
            dsimp only []
            rw [if_pos (Prod.ext hur (Prod.ext hsuf rfl) : (splitEquiv.symm (pre', ur, suf) r, (fun i : {i : Fin s // r.1 < i.1} => splitEquiv.symm (pre', ur, suf) i.1, x)) = (ur, suf, x)),
              hfactor, hur, hpre, hsuf_indep pre']; ring
          · intro x' _ hne; exact Finset.sum_eq_zero fun ω _ => by
              rw [if_neg]; intro h; exact hne (congrArg (fun p => p.2.2) h)
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hne; exact Finset.sum_eq_zero fun xω _ => by
            rw [if_neg]; intro h; apply hne
            have h1 : (fun i : {i : Fin s // i.1 < r.1} => splitEquiv.symm (pre', p) i.1,
                splitEquiv.symm (pre', p) r,
                fun i : {i : Fin s // r.1 < i.1} => splitEquiv.symm (pre', p) i.1) = (pre', p.1, p.2) :=
              splitEquiv.apply_symm_apply (pre', p)
            have hur : splitEquiv.symm (pre', p) r = p.1 := congrArg (fun q => q.2.1) h1
            have hsuf : (fun i : {i : Fin s // r.1 < i.1} => splitEquiv.symm (pre', p) i.1) = p.2 :=
              congrArg (fun q => q.2.2) h1
            exact Prod.ext (hur.symm.trans (congrArg Prod.fst h)) (hsuf.symm.trans (congrArg (fun q => q.2.1) h))
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, ← Finset.sum_mul, (Kpre ur).sum_one, one_mul]
    have hL' : (∑ t : (Fin s → α) × X × Ω,
          if (fun i : {i : Fin s // i.1 < r.1} => t.1 i.1, t.1 r,
                (fun i : {i : Fin s // r.1 < i.1} => t.1 i.1, t.2.1)) = (pre, ur, suf, x)
          then P.pmf (t.2.1, t.2.2) * (backwardChainChannel s init K t.2.1).pmf t.1 else 0) =
        (∑ t : (Fin s → α) × X × Ω,
          if (t.1 r, (fun i : {i : Fin s // r.1 < i.1} => t.1 i.1, t.2.1)) = (ur, suf, x)
          then P.pmf (t.2.1, t.2.2) * (backwardChainChannel s init K t.2.1).pmf t.1 else 0) * (Kpre ur).pmf pre := by
      rw [hlhs, hrhs]; ring
    convert hL' using 1
    · refine Finset.sum_congr rfl fun t _ => by simp
    · congr 1; refine Finset.sum_congr rfl fun t _ => by simp
  rw [hmap_eq]
  exact coupleAux_isMarkovChain Dmid Kpre

/-- Marginal law of coordinate `r` under `backwardChainChannel s init K x`, computed from the top down. -/
private def backwardChainLaw {X α : Type} [Fintype X] [Fintype α]
    (s : ℕ) (init : X → α) (K : Fin s → Channel α α) (x : X) :
    ∀ (d : ℕ), d < s → ProbDist α
  | 0, hd => K ⟨s - 1, by omega⟩ (init x)
  | d + 1, hd =>
      let prev := backwardChainLaw s init K x d (by omega)
      { pmf := fun a => ∑ b : α, prev.pmf b * (K ⟨s - 1 - (d + 1), by omega⟩ b).pmf a
        nonneg := fun a => Finset.sum_nonneg fun b _ => mul_nonneg (prev.nonneg b) ((K _ b).nonneg a)
        sum_one := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (K _ _).sum_one, mul_one]
          exact prev.sum_one }

private lemma backwardChain_marginal {X α : Type} [Fintype X] [Fintype α]
    (s : ℕ) (init : X → α) (K : Fin s → Channel α α) (x : X) :
    ∀ (d : ℕ) (hd : d < s),
      (backwardChainChannel s init K x).map (fun u => u ⟨s - 1 - d, by omega⟩) =
        backwardChainLaw s init K x d hd
  | 0, hd => by
      classical
      let r : Fin s := ⟨s - 1, by omega⟩
      have hr1 : r.1 = s - 1 := rfl
      apply ProbDist.ext_pmf; funext a
      dsimp only [ProbDist.map, backwardChainLaw, backwardChainChannel]
      let eSplit : (Fin s → α) ≃ (Fin r.1 → α) × α :=
        { toFun := fun u => (fun i => u ⟨i.1, by omega⟩, u r)
          invFun := fun p i => if h : i.1 < r.1 then p.1 ⟨i.1, h⟩ else p.2
          left_inv := fun u => funext fun i => by
            by_cases h : i.1 < r.1
            · simp [h]
            · have hr : i = r := by ext; have := i.2; omega
              simp [h, hr]
          right_inv := fun ⟨pre, ur⟩ => Prod.ext (funext fun i => by simp [i.2]) (by simp) }
      rw [← Fintype.sum_equiv eSplit.symm (fun q =>
        if eSplit.symm q r = a then
          ∏ i : Fin s, (K i (if h : i.1 + 1 < s then eSplit.symm q ⟨i.1 + 1, h⟩ else init x)).pmf (eSplit.symm q i)
        else 0) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single a]
      · have hterm : ∀ pre : Fin r.1 → α,
            (if eSplit.symm (pre, a) r = a then
              ∏ i : Fin s, (K i (if h : i.1 + 1 < s then eSplit.symm (pre, a) ⟨i.1 + 1, h⟩ else init x)).pmf
                (eSplit.symm (pre, a) i) else 0) =
            (∏ i : Fin r.1, (K ⟨i.1, by omega⟩ (if h : i.1 + 1 < r.1 then pre ⟨i.1 + 1, h⟩ else a)).pmf (pre i)) *
            (K r (init x)).pmf a := fun pre => by
          have hr_val : eSplit.symm (pre, a) r = a := by
            change (if h : r.1 < r.1 then pre ⟨r.1, h⟩ else a) = a; rw [dif_neg (lt_irrefl _)]
          rw [if_pos hr_val, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin s => i.1 < r.1)]
          congr 1
          · refine (Finset.prod_bij (fun (i : Fin r.1) _ => (⟨i.1, by omega⟩ : Fin s))
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun i₁ _ i₂ _ h => by ext; simpa using congrArg Fin.val h)
              (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ => by
                have hi : eSplit.symm (pre, a) ⟨i.1, by omega⟩ = pre i := by
                  change (if h : i.1 < r.1 then pre ⟨i.1, h⟩ else a) = pre i; rw [dif_pos i.2]
                rw [hi]
                by_cases h : i.1 + 1 < r.1
                · have h' : i.1 + 1 < s := by omega
                  rw [dif_pos h, dif_pos h']
                  have he : eSplit.symm (pre, a) ⟨i.1 + 1, h'⟩ = pre ⟨i.1 + 1, h⟩ := by
                    change (if h2 : i.1 + 1 < r.1 then pre ⟨i.1 + 1, h2⟩ else a) = pre ⟨i.1 + 1, h⟩
                    rw [dif_pos h]
                  exact congrArg (fun v => (K ⟨i.1, by omega⟩ v).pmf (pre i)) he.symm
                · have h' : i.1 + 1 < s := by omega
                  rw [dif_neg h, dif_pos h']
                  have heq : (⟨i.1 + 1, h'⟩ : Fin s) = r := by ext; dsimp; omega
                  rw [heq, hr_val])).symm
          · have hfilt : Finset.univ.filter (fun i : Fin s => ¬(i.1 < r.1)) = {r} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro h; ext; have := i.2; omega
              · rintro rfl; omega
            rw [hfilt, Finset.prod_singleton, hr_val, dif_neg (by omega)]
        simp_rw [hterm, ← Finset.sum_mul]
        rw [backwardChain_sum_one r.1 (fun i => K ⟨i.1, by omega⟩) a, one_mul]
      · intro b _ hne; exact Finset.sum_eq_zero fun pre _ => by
          have hb : eSplit.symm (pre, b) r = b := by
            change (if h : r.1 < r.1 then pre ⟨r.1, h⟩ else b) = b; rw [dif_neg (lt_irrefl _)]
          rw [hb, if_neg hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  | d + 1, hd => by
      classical
      let r : Fin s := ⟨s - 1 - (d + 1), by omega⟩
      let r1 : Fin s := ⟨s - 1 - d, by omega⟩
      have hr1_eq : r.1 + 1 = r1.1 := by dsimp [r, r1]; omega
      have ih := backwardChain_marginal s init K x d (by omega)
      apply ProbDist.ext_pmf; funext a
      dsimp only [ProbDist.map, backwardChainLaw]
      -- Compute marginal of (u r, u r1) by splitting Fin s into {i < r}, {r}, {i > r}
      let eSplit : (Fin s → α) ≃ (Fin r.1 → α) × α × ({i : Fin s // r.1 < i.1} → α) :=
        { toFun := fun u => (fun i => u ⟨i.1, by omega⟩, u r, fun i => u i.1)
          invFun := fun p i =>
            if h1 : i.1 < r.1 then p.1 ⟨i.1, h1⟩
            else if h2 : r.1 < i.1 then p.2.2 ⟨i, h2⟩
            else p.2.1
          left_inv := fun u => funext fun i => by
            by_cases h1 : i.1 < r.1
            · simp [h1]
            · by_cases h2 : r.1 < i.1
              · simp [h1, h2]
              · simp [h1, h2, show i = r by ext; omega]
          right_inv := fun ⟨pre, ur, suf⟩ =>
            Prod.ext (funext fun i => by simp [i.2])
              (Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [show ¬(i.1 < r.1) by omega, hi])) }
      have hfactor : ∀ (pre : Fin r.1 → α) (ur : α) (suf : {i : Fin s // r.1 < i.1} → α),
          (backwardChainChannel s init K x).pmf (eSplit.symm (pre, ur, suf)) =
          (∏ i : Fin r.1, (K ⟨i.1, by omega⟩ (if h : i.1 + 1 < r.1 then pre ⟨i.1 + 1, h⟩ else ur)).pmf (pre i)) *
          (K r (suf ⟨r1, by dsimp [r, r1]; omega⟩)).pmf ur *
          ∏ i ∈ (Finset.univ.filter (fun i : Fin s => r.1 < i.1)),
            (K i (if h : i.1 + 1 < s then eSplit.symm (pre, ur, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
              (eSplit.symm (pre, ur, suf) i) := fun pre ur suf => by
        dsimp only [backwardChainChannel]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin s => i.1 < r.1)]
        have hpart : (Finset.univ.filter (fun i : Fin s => ¬(i.1 < r.1))) =
            insert r (Finset.univ.filter (fun i : Fin s => r.1 < i.1)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; by_cases hlt : r.1 < i.1
            · exact Or.inr hlt
            · exact Or.inl (by ext; omega)
          · rintro (rfl | hlt) <;> omega
        rw [hpart, Finset.prod_insert (by simp), ← mul_assoc]
        congr 1; congr 1
        · refine (Finset.prod_bij (fun (i : Fin r.1) _ => (⟨i.1, by omega⟩ : Fin s))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun i₁ _ i₂ _ h => by ext; simpa using congrArg Fin.val h)
            (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ => by
              have hi : eSplit.symm (pre, ur, suf) ⟨i.1, by omega⟩ = pre i := by
                change (if h1 : i.1 < r.1 then pre ⟨i.1, h1⟩ else _) = pre i; rw [dif_pos i.2]
              rw [hi]
              by_cases h : i.1 + 1 < r.1
              · have h' : i.1 + 1 < s := by omega
                rw [dif_pos h, dif_pos h']
                have he : eSplit.symm (pre, ur, suf) ⟨i.1 + 1, h'⟩ = pre ⟨i.1 + 1, h⟩ := by
                  change (if h1 : i.1 + 1 < r.1 then pre ⟨i.1 + 1, h1⟩ else _) = pre ⟨i.1 + 1, h⟩
                  rw [dif_pos h]
                exact congrArg (fun v => (K ⟨i.1, by omega⟩ v).pmf (pre i)) he.symm
              · have h' : i.1 + 1 < s := by omega
                rw [dif_neg h, dif_pos h']
                have heq : (⟨i.1 + 1, h'⟩ : Fin s) = r := by ext; dsimp; omega
                rw [heq]
                have he : eSplit.symm (pre, ur, suf) r = ur := by
                  change (if h1 : r.1 < r.1 then _ else if h2 : r.1 < r.1 then _ else ur) = ur
                  rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
                exact congrArg (fun v => (K ⟨i.1, by omega⟩ v).pmf (pre i)) he.symm)).symm
        · have hr_val : eSplit.symm (pre, ur, suf) r = ur := by
            change (if h1 : r.1 < r.1 then _ else if h2 : r.1 < r.1 then _ else ur) = ur
            rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
          have hnext : r.1 + 1 < s := by dsimp [r]; omega
          rw [hr_val, dif_pos hnext]
          have heq : (⟨r.1 + 1, hnext⟩ : Fin s) = r1 := by ext; exact hr1_eq
          rw [heq]
          have h1 : ¬(r1.1 < r.1) := by omega
          have h2 : r.1 < r1.1 := by omega
          change (K r (if h1' : r1.1 < r.1 then _ else if h2' : r.1 < r1.1 then suf ⟨r1, h2'⟩ else ur)).pmf ur = _
          rw [dif_neg h1, dif_pos h2]
      -- Note suffix product depends only on `suf`!
      have hsuf_eq : ∀ (pre₁ : Fin r.1 → α) (ur₁ : α) (pre₂ : Fin r.1 → α) (ur₂ : α) (suf : {i : Fin s // r.1 < i.1} → α),
          ∏ i ∈ (Finset.univ.filter (fun i : Fin s => r.1 < i.1)),
            (K i (if h : i.1 + 1 < s then eSplit.symm (pre₁, ur₁, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
              (eSplit.symm (pre₁, ur₁, suf) i) =
          ∏ i ∈ (Finset.univ.filter (fun i : Fin s => r.1 < i.1)),
            (K i (if h : i.1 + 1 < s then eSplit.symm (pre₂, ur₂, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
              (eSplit.symm (pre₂, ur₂, suf) i) := by
        intro pre₁ ur₁ pre₂ ur₂ suf
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hval : ∀ (j : Fin s) (hj : r.1 < j.1), eSplit.symm (pre₁, ur₁, suf) j = eSplit.symm (pre₂, ur₂, suf) j := fun j hj => by
          change (if h1 : j.1 < r.1 then _ else if h2 : r.1 < j.1 then suf ⟨j, h2⟩ else ur₁) =
                 (if h1 : j.1 < r.1 then _ else if h2 : r.1 < j.1 then suf ⟨j, h2⟩ else ur₂)
          rw [dif_neg (show ¬(j.1 < r.1) by omega), dif_neg (show ¬(j.1 < r.1) by omega), dif_pos hj, dif_pos hj]
        rw [hval i hi]
        by_cases h : i.1 + 1 < s
        · rw [dif_pos h, dif_pos h, hval ⟨i.1 + 1, h⟩ (by dsimp; omega)]
        · rw [dif_neg h, dif_neg h]
      -- Express LHS using eSplit.symm
      rw [← Fintype.sum_equiv eSplit.symm (fun q =>
        if eSplit.symm q r = a then (backwardChainChannel s init K x).pmf (eSplit.symm q) else 0) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      -- Pull sum over suf outside, fix ur = a, sum over pre = 1
      have hL :
          ∑ p : α × ({i : Fin s // r.1 < i.1} → α), ∑ pre : Fin r.1 → α,
            (if eSplit.symm (pre, p) r = a then (backwardChainChannel s init K x).pmf (eSplit.symm (pre, p)) else 0) =
          ∑ suf : {i : Fin s // r.1 < i.1} → α,
            (K r (suf ⟨r1, by dsimp [r, r1]; omega⟩)).pmf a *
            (∏ i ∈ (Finset.univ.filter (fun i : Fin s => r.1 < i.1)),
              (K i (if h : i.1 + 1 < s then eSplit.symm (fun _ => a, a, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
                (eSplit.symm (fun _ => a, a, suf) i)) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun suf _ => ?_
          have hpre_term : ∀ pre : Fin r.1 → α,
              (if eSplit.symm (pre, a, suf) r = a then (backwardChainChannel s init K x).pmf (eSplit.symm (pre, a, suf)) else 0) =
              (∏ i : Fin r.1, (K ⟨i.1, by omega⟩ (if h : i.1 + 1 < r.1 then pre ⟨i.1 + 1, h⟩ else a)).pmf (pre i)) *
              ((K r (suf ⟨r1, by dsimp [r, r1]; omega⟩)).pmf a *
                (∏ i ∈ (Finset.univ.filter (fun i : Fin s => r.1 < i.1)),
                  (K i (if h : i.1 + 1 < s then eSplit.symm (fun _ => a, a, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
                    (eSplit.symm (fun _ => a, a, suf) i))) := fun pre => by
            rw [if_pos (by simp [eSplit]), hfactor pre a suf, hsuf_eq pre a (fun _ => a) a suf, mul_assoc]
          simp_rw [hpre_term, ← Finset.sum_mul]
          rw [backwardChain_sum_one r.1 (fun i => K ⟨i.1, by omega⟩) a, one_mul]
        · intro b _ hne; exact Finset.sum_eq_zero fun suf _ => Finset.sum_eq_zero fun pre _ => by simp [eSplit, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Express (backwardChainLaw ... d).pmf b via ih!
      have hih_pmf : ∀ b : α,
          (backwardChainLaw s init K x d (by omega)).pmf b =
          ∑ suf : {i : Fin s // r.1 < i.1} → α,
            if suf ⟨r1, by dsimp [r, r1]; omega⟩ = b then
              ∏ i ∈ (Finset.univ.filter (fun i : Fin s => r.1 < i.1)),
                (K i (if h : i.1 + 1 < s then eSplit.symm (fun _ => a, a, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
                  (eSplit.symm (fun _ => a, a, suf) i)
            else 0 := fun b => by
        rw [← ih]; dsimp only [ProbDist.map]
        rw [← Fintype.sum_equiv eSplit.symm (fun q =>
          if eSplit.symm q r1 = b then (backwardChainChannel s init K x).pmf (eSplit.symm q) else 0) _ (fun _ => rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun suf _ => ?_
        have hr1_eq' : ∀ (pre : Fin r.1 → α) (ur : α),
            eSplit.symm (pre, ur, suf) r1 = suf ⟨r1, by dsimp [r, r1]; omega⟩ := fun pre ur => by
          change (if h1 : r1.1 < r.1 then _ else if h2 : r.1 < r1.1 then suf ⟨r1, h2⟩ else ur) = _
          rw [dif_neg (show ¬(r1.1 < r.1) by omega), dif_pos (show r.1 < r1.1 by omega)]
        by_cases hb : suf ⟨r1, by dsimp [r, r1]; omega⟩ = b
        · rw [if_pos hb]
          have hinner : ∀ ur : α,
              ∑ pre : Fin r.1 → α,
                (if eSplit.symm (pre, ur, suf) r1 = b then (backwardChainChannel s init K x).pmf (eSplit.symm (pre, ur, suf)) else 0) =
              (K r (suf ⟨r1, by dsimp [r, r1]; omega⟩)).pmf ur *
              ∏ i ∈ (Finset.univ.filter (fun i : Fin s => r.1 < i.1)),
                (K i (if h : i.1 + 1 < s then eSplit.symm (fun _ => a, a, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
                  (eSplit.symm (fun _ => a, a, suf) i) := fun ur => by
            have h1 : ∀ pre : Fin r.1 → α,
                (if eSplit.symm (pre, ur, suf) r1 = b then (backwardChainChannel s init K x).pmf (eSplit.symm (pre, ur, suf)) else 0) =
                (∏ i : Fin r.1, (K ⟨i.1, by omega⟩ (if h : i.1 + 1 < r.1 then pre ⟨i.1 + 1, h⟩ else ur)).pmf (pre i)) *
                ((K r (suf ⟨r1, by dsimp [r, r1]; omega⟩)).pmf ur *
                  ∏ i ∈ (Finset.univ.filter (fun i : Fin s => r.1 < i.1)),
                    (K i (if h : i.1 + 1 < s then eSplit.symm (fun _ => a, a, suf) ⟨i.1 + 1, h⟩ else init x)).pmf
                      (eSplit.symm (fun _ => a, a, suf) i)) := fun pre => by
              rw [hr1_eq', if_pos hb, hfactor pre ur suf, hsuf_eq pre ur (fun _ => a) a suf, mul_assoc]
            simp_rw [h1, ← Finset.sum_mul]
            rw [backwardChain_sum_one r.1 (fun i => K ⟨i.1, by omega⟩) ur, one_mul]
          simp_rw [hinner, ← Finset.sum_mul, (K r _).sum_one, one_mul]
        · rw [if_neg hb]
          exact Finset.sum_eq_zero fun ur _ => Finset.sum_eq_zero fun pre _ => by rw [hr1_eq', if_neg hb]
      rw [hL]
      simp_rw [hih_pmf, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun suf _ => ?_
      rw [Finset.sum_eq_single (suf ⟨r1, by dsimp [r, r1]; omega⟩)]
      · rw [if_pos rfl, mul_comm]
      · intro b _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 3. Mutual Information of a Disjoint Sum Mixture Channel -/

private def sumMixChannel {X α β : Type} [Fintype X] [Fintype α] [Fintype β]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q₁ : Channel X α) (Q₂ : Channel X β) : Channel X (α ⊕ β) :=
  fun x =>
    { pmf := fun z => match z with
        | Sum.inl a => p * (Q₁ x).pmf a
        | Sum.inr b => (1 - p) * (Q₂ x).pmf b
      nonneg := fun z => by cases z with
        | inl a => exact mul_nonneg hp0 ((Q₁ x).nonneg a)
        | inr b => exact mul_nonneg (by linarith) ((Q₂ x).nonneg b)
      sum_one := by
        rw [Fintype.sum_sum_type, ← Finset.mul_sum, ← Finset.mul_sum,
          (Q₁ x).sum_one, (Q₂ x).sum_one]; ring }

private lemma shannonEntropy_sumMix {α β : Type} [Fintype α] [Fintype β]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D₁ : ProbDist α) (D₂ : ProbDist β) :
    let D : ProbDist (α ⊕ β) :=
      { pmf := fun z => match z with | Sum.inl a => p * D₁.pmf a | Sum.inr b => (1 - p) * D₂.pmf b
        nonneg := fun z => by cases z with
          | inl a => exact mul_nonneg hp0 (D₁.nonneg a)
          | inr b => exact mul_nonneg (by linarith) (D₂.nonneg b)
        sum_one := by rw [Fintype.sum_sum_type, ← Finset.mul_sum, ← Finset.mul_sum, D₁.sum_one, D₂.sum_one]; ring }
    shannonEntropy D =
      negPLogP p + negPLogP (1 - p) + p * shannonEntropy D₁ + (1 - p) * shannonEntropy D₂ := by
  intro D
  have hmul : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → negPLogP (u * v) = u * negPLogP v + v * negPLogP u := by
    intro u v hu hv
    by_cases hu0 : u = 0
    · subst hu0; simp [negPLogP]
    · by_cases hv0 : v = 0
      · subst hv0; simp [negPLogP]
      · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
        unfold negPLogP log2
        rw [if_neg (not_le.mpr (mul_pos hu' hv')), if_neg (not_le.mpr hv'), if_neg (not_le.mpr hu'), Real.log_mul hu'.ne' hv'.ne']; ring
  unfold shannonEntropy
  rw [Fintype.sum_sum_type]
  dsimp only [D]
  have h1 : ∑ a : α, negPLogP (p * D₁.pmf a) = p * ∑ a : α, negPLogP (D₁.pmf a) + negPLogP p := by
    simp_rw [hmul p _ hp0 (D₁.nonneg _), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, D₁.sum_one, one_mul]
  have h2 : ∑ b : β, negPLogP ((1 - p) * D₂.pmf b) = (1 - p) * ∑ b : β, negPLogP (D₂.pmf b) + negPLogP (1 - p) := by
    simp_rw [hmul (1 - p) _ (by linarith) (D₂.nonneg _), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, D₂.sum_one, one_mul]
  rw [h1, h2]; ring

private lemma shannonEntropy_jointOfChannel {X γ : Type} [Fintype X] [Fintype γ]
    (PX : ProbDist X) (Q : Channel X γ) :
    shannonEntropy (jointOfChannel PX Q) =
      shannonEntropy PX + ∑ x : X, PX.pmf x * shannonEntropy (Q x) := by
  have hmul : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → negPLogP (u * v) = u * negPLogP v + v * negPLogP u := by
    intro u v hu hv
    by_cases hu0 : u = 0
    · subst hu0; simp [negPLogP]
    · by_cases hv0 : v = 0
      · subst hv0; simp [negPLogP]
      · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
        unfold negPLogP log2
        rw [if_neg (not_le.mpr (mul_pos hu' hv')), if_neg (not_le.mpr hv'), if_neg (not_le.mpr hu'), Real.log_mul hu'.ne' hv'.ne']; ring
  unfold shannonEntropy; dsimp only [jointOfChannel]
  rw [Fintype.sum_prod_type]
  have hrew : ∑ x : X, ∑ z : γ, negPLogP (PX.pmf x * (Q x).pmf z) =
      ∑ x : X, (PX.pmf x * ∑ z : γ, negPLogP ((Q x).pmf z) + (∑ z : γ, (Q x).pmf z) * negPLogP (PX.pmf x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [hmul _ _ (PX.nonneg x) ((Q x).nonneg _), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hrew, Finset.sum_add_distrib]
  simp_rw [(Q _).sum_one, one_mul]; ring

private lemma mutualInfo_sumMixChannel {X α β : Type} [Fintype X] [Fintype α] [Fintype β]
    (PX : ProbDist X) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q₁ : Channel X α) (Q₂ : Channel X β) :
    mutualInfo (jointOfChannel PX (sumMixChannel p hp0 hp1 Q₁ Q₂)) =
      p * mutualInfo (jointOfChannel PX Q₁) + (1 - p) * mutualInfo (jointOfChannel PX Q₂) := by
  have hmi : ∀ {γ : Type} [Fintype γ] (Q : Channel X γ),
      mutualInfo (jointOfChannel PX Q) =
        shannonEntropy (jointOfChannel PX Q).snd - ∑ x : X, PX.pmf x * shannonEntropy (Q x) := fun Q => by
    have hfst : (jointOfChannel PX Q).fst = PX := by
      apply ProbDist.ext_pmf; funext x
      dsimp only [ProbDist.fst, jointOfChannel]; rw [← Finset.mul_sum, (Q x).sum_one, mul_one]
    unfold mutualInfo; rw [shannonEntropy_jointOfChannel, hfst]; ring
  rw [hmi, hmi, hmi]
  let M₁ := (jointOfChannel PX Q₁).snd
  let M₂ := (jointOfChannel PX Q₂).snd
  have hsnd : (jointOfChannel PX (sumMixChannel p hp0 hp1 Q₁ Q₂)).snd =
      { pmf := fun z => match z with | Sum.inl a => p * M₁.pmf a | Sum.inr b => (1 - p) * M₂.pmf b
        nonneg := fun z => by cases z with
          | inl a => exact mul_nonneg hp0 (M₁.nonneg a)
          | inr b => exact mul_nonneg (by linarith) (M₂.nonneg b)
        sum_one := by rw [Fintype.sum_sum_type, ← Finset.mul_sum, ← Finset.mul_sum, M₁.sum_one, M₂.sum_one]; ring } := by
    apply ProbDist.ext_pmf; funext z
    dsimp only [ProbDist.snd, jointOfChannel, sumMixChannel, M₁, M₂]
    cases z with
    | inl a => simp_rw [← mul_assoc, mul_comm _ p, mul_assoc, ← Finset.mul_sum]
    | inr b => simp_rw [← mul_assoc, mul_comm _ (1 - p), mul_assoc, ← Finset.mul_sum]
  rw [hsnd, shannonEntropy_sumMix p hp0 hp1 M₁ M₂]
  have hcond : ∀ x : X,
      shannonEntropy (sumMixChannel p hp0 hp1 Q₁ Q₂ x) =
      negPLogP p + negPLogP (1 - p) + p * shannonEntropy (Q₁ x) + (1 - p) * shannonEntropy (Q₂ x) := fun x =>
    shannonEntropy_sumMix p hp0 hp1 (Q₁ x) (Q₂ x)
  simp_rw [hcond, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PX.sum_one, one_mul]
  have hsum1 : ∑ x : X, PX.pmf x * (p * shannonEntropy (Q₁ x)) = p * ∑ x : X, PX.pmf x * shannonEntropy (Q₁ x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  have hsum2 : ∑ x : X, PX.pmf x * ((1 - p) * shannonEntropy (Q₂ x)) = (1 - p) * ∑ x : X, PX.pmf x * shannonEntropy (Q₂ x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum1, hsum2]; ring

private lemma condEntropy_swap_right {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    (D : ProbDist Ω) (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    condEntropy (D.map (fun ω => (f ω, (g ω, h ω)))) =
      condEntropy (D.map (fun ω => (f ω, (h ω, g ω)))) := by
  have h1 := (condEntropy_map_prodCongr (D.map (fun ω => (f ω, (g ω, h ω)))) (Equiv.refl _) (Equiv.prodComm _ _)).symm
  rw [InfoTheory.Bridge.map_comp_eq] at h1; exact h1

private lemma condEntropy_swap_left {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    (D : ProbDist Ω) (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    condEntropy (D.map (fun ω => ((f ω, g ω), h ω))) =
      condEntropy (D.map (fun ω => ((g ω, f ω), h ω))) := by
  have h1 := (condEntropy_map_prodCongr (D.map (fun ω => ((f ω, g ω), h ω))) (Equiv.prodComm _ _) (Equiv.refl _)).symm
  rw [InfoTheory.Bridge.map_comp_eq] at h1; exact h1

/-- If `U* - X - Y` and `I(U*; X) = H(X)`, then `I(X; Y) = I(U*; Y)`. -/
private lemma mutualInfo_eq_of_full_info {X Y Ustar : Type} [Fintype X] [Fintype Y] [Fintype Ustar]
    (PX : ProbDist X) (W : Channel X Y) (Qstar : Channel X Ustar)
    (hfull : mutualInfo ((coupleAux (jointOfChannel PX W) Qstar).map (fun t => (t.1, t.2.1))) = shannonEntropy PX) :
    mutualInfo (jointOfChannel PX W) =
      mutualInfo ((coupleAux (jointOfChannel PX W) Qstar).map (fun t => (t.1, t.2.2))) := by
  let D3 := coupleAux (jointOfChannel PX W) Qstar
  have hHX_U : condEntropy (D3.map (fun t => (t.2.1, t.1))) = 0 := by
    have h1 : mutualInfo (D3.map (fun t => (t.2.1, t.1))) = shannonEntropy PX := by
      rw [← hfull, mutualInfo_comm']; congr 1; rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [mutualInfo_eq_fst_sub_condEntropy] at h1
    have hfst : (D3.map (fun t => (t.2.1, t.1))).fst = PX := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      have h2 := congrArg (fun d => d.map Prod.fst) (coupleAux_marg (jointOfChannel PX W) Qstar)
      rw [InfoTheory.Bridge.map_comp_eq] at h2
      refine h2.trans ?_
      apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.map, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp only [↓reduceIte]; rw [← Finset.mul_sum, (W x).sum_one, mul_one]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfst] at h1; linarith
  have hmk : condEntropy (D3.map (fun t => (t.2.2, (t.2.1, t.1)))) =
      condEntropy (D3.map (fun t => (t.2.2, t.2.1))) := by
    have hm := coupleAux_isMarkovChain (jointOfChannel PX W) Qstar
    unfold IsMarkovChain at hm
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hm
    have hm' : condEntropy (D3.map (fun t => (t.1, t.2.1))) - condEntropy (D3.map (fun t => (t.1, (t.2.2, t.2.1)))) = 0 := hm
    have h1 := condEntropy_chain_rule D3 (fun t => t.1) (fun t => t.2.2) (fun t => t.2.1)
    have h2 := condEntropy_chain_rule D3 (fun t => t.2.2) (fun t => t.1) (fun t => t.2.1)
    have hsw1 := condEntropy_swap_left D3 (fun t => t.1) (fun t => t.2.2) (fun t => t.2.1)
    have hsw2 := condEntropy_swap_right D3 (fun t => t.2.2) (fun t => t.1) (fun t => t.2.1)
    have hsw3 := condEntropy_swap_right D3 (fun t => t.1) (fun t => t.2.2) (fun t => t.2.1)
    linarith
  have hHY_U_eq : condEntropy (D3.map (fun t => (t.2.2, t.1))) = condEntropy (D3.map (fun t => (t.2.2, t.2.1))) := by
    apply le_antisymm
    · have h1 : condEntropy (D3.map (fun t => (t.2.2, t.1))) ≤ condEntropy (D3.map (fun t => ((t.2.2, t.2.1), t.1))) := by
        have hch := condEntropy_chain_rule D3 (fun t => t.2.2) (fun t => t.2.1) (fun t => t.1)
        have hnn := condEntropy_nonneg (D3.map (fun t => (t.2.1, (t.2.2, t.1))))
        linarith
      have h2 := condEntropy_chain_rule D3 (fun t => t.2.1) (fun t => t.2.2) (fun t => t.1)
      have hsw := condEntropy_swap_left D3 (fun t => t.2.2) (fun t => t.2.1) (fun t => t.1)
      linarith
    · rw [← hmk]
      exact condEntropy_mono_right D3 (fun t => t.2.2) (fun t => t.2.1) (fun t => t.1)
  rw [mutualInfo_comm' (jointOfChannel PX W), mutualInfo_eq_fst_sub_condEntropy,
    mutualInfo_comm' (D3.map (fun t => (t.1, t.2.2))), mutualInfo_eq_fst_sub_condEntropy]
  have hsw1 : (jointOfChannel PX W).map Prod.swap = D3.map (fun t => (t.2.2, t.2.1)) := by
    have hm := congrArg (fun d => d.map Prod.swap) (coupleAux_marg (jointOfChannel PX W) Qstar)
    rw [InfoTheory.Bridge.map_comp_eq] at hm; exact hm.symm
  have hsw2 : (D3.map (fun t => (t.1, t.2.2))).map Prod.swap = D3.map (fun t => (t.2.2, t.1)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hsw1, hsw2, hHY_U_eq]
  congr 1; rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl

/-- If `U* - X - Y` and `I(U*; X) = 0`, then `I(U*; Y) = 0`. -/
private lemma mutualInfo_zero_of_markov_zero {X Y Ustar : Type} [Fintype X] [Fintype Y] [Fintype Ustar]
    (PX : ProbDist X) (W : Channel X Y) (Qstar : Channel X Ustar)
    (hzero : mutualInfo ((coupleAux (jointOfChannel PX W) Qstar).map (fun t => (t.1, t.2.1))) = 0) :
    mutualInfo ((coupleAux (jointOfChannel PX W) Qstar).map (fun t => (t.1, t.2.2))) = 0 := by
  let D3 := coupleAux (jointOfChannel PX W) Qstar
  apply le_antisymm _ (InfoTheory.Bridge.mutualInfo_nonneg _)
  have hmk : condEntropy (D3.map (fun t => (t.1, (t.2.1, t.2.2)))) =
      condEntropy (D3.map (fun t => (t.1, t.2.1))) := by
    have hm := coupleAux_isMarkovChain (jointOfChannel PX W) Qstar
    unfold IsMarkovChain at hm
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hm
    have hm' : condEntropy (D3.map (fun t => (t.1, t.2.1))) - condEntropy (D3.map (fun t => (t.1, (t.2.2, t.2.1)))) = 0 := hm
    have hsw := condEntropy_swap_right D3 (fun t => t.1) (fun t => t.2.2) (fun t => t.2.1)
    linarith
  have hle : condEntropy (D3.map (fun t => (t.1, t.2.1))) ≤ condEntropy (D3.map (fun t => (t.1, t.2.2))) := by
    rw [← hmk]
    exact condEntropy_mono_right D3 (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2)
  rw [mutualInfo_eq_fst_sub_condEntropy] at hzero ⊢
  have hfst : (D3.map (fun t => (t.1, t.2.2))).fst = (D3.map (fun t => (t.1, t.2.1))).fst := by
    rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hfst]; linarith

/-! ### 4. Building the Upper-Endpoint Chain for Arbitrary Finite `X` -/

/-- Given a single-letter channel `Q* : Channel X U*` with `I(U*; X) = t*`,
    and a strictly increasing grid `0 = τ_0 < ... < τ_{s+1} = L` with `τ r* = t*`,
    build a `NestedChain` `C` with uniform stage alphabet `U* ⊕ X` (cardinality `|U*| + |X|`)
    such that `I(U_r; X) = τ_r` for every `r` and `I(U_{r*}; Y) = I(U*; Y)`. -/
lemma build_upper_chain {X Y Ustar : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Ustar]
    (PX : ProbDist X) (W : Channel X Y) (Qstar : Channel X Ustar)
    {s : ℕ} (τ : Fin (s + 2) → ℝ) (hτ0 : τ 0 = 0) (hτL : τ (Fin.last (s + 1)) = shannonEntropy PX)
    (hτ_inc : StrictMono τ) (rstar : Fin (s + 2))
    (htstar : τ rstar = mutualInfo ((coupleAux (jointOfChannel PX W) Qstar).map (fun t => (t.1, t.2.1))))
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (P : ProbDist (X × (∀ j : Fin 3, Fin3Out (Option X) (Option X) Y j)))
    (hPX : P.fst = PX)
    (hP0 : P.map (fun t => (t.1, (t.2 0 : Option X))) = jointOfChannel PX (erasureChannelGen a ha0 ha1))
    (hP1 : P.map (fun t => (t.1, (t.2 1 : Option X))) = jointOfChannel PX (erasureChannelGen b hb0 hb1))
    (hP2 : P.map (fun t => (t.1, (t.2 2 : Y))) = jointOfChannel PX W) :
    ∃ C : NestedChain P s,
      (∀ r : Fin s, Fintype.card (C.U r) ≤ Fintype.card Ustar + Fintype.card X) ∧
      (∀ r : Fin (s + 2), mutualInfo (C.joint.map (fun t => (C.stageVal r t, t.2.1))) = τ r) ∧
      mutualInfo (C.joint.map (fun t => (C.stageVal rstar t, (t.2.2 2 : Y)))) =
        mutualInfo ((coupleAux (jointOfChannel PX W) Qstar).map (fun t => (t.1, t.2.2))) := by
  classical
  let L := shannonEntropy PX
  haveI : Nonempty X := probDist_nonempty PX
  let x₀ : X := Classical.arbitrary X
  -- Helper channels on X
  let idCh : Channel X X := fun x =>
    { pmf := fun x' => if x' = x then 1 else 0
      nonneg := fun x' => by split_ifs <;> norm_num
      sum_one := by simp }
  let constCh : Channel X X := fun _ =>
    { pmf := fun x' => if x' = x₀ then 1 else 0
      nonneg := fun x' => by split_ifs <;> norm_num
      sum_one := by simp }
  have hMI_Qstar : mutualInfo (jointOfChannel PX Qstar) = τ rstar := by
    rw [htstar, mutualInfo_comm']
    congr 1; apply ProbDist.ext_pmf; funext ⟨u, x⟩
    dsimp only [ProbDist.map, coupleAux, jointOfChannel]
    rw [Finset.sum_eq_single (x, u)]
    · simp only [Prod.swap_prod_mk, ↓reduceIte]
      have : ∑ t : Ustar × X × Y,
          (if (t.1, t.2.1) = (u, x) then (PX.pmf t.2.1 * (W t.2.1).pmf t.2.2) * (Qstar t.2.1).pmf t.1 else 0) =
          PX.pmf x * (Qstar x).pmf u := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · simp only [↓reduceIte]
            simp_rw [mul_right_comm (PX.pmf x) _ ((Qstar x).pmf u), ← Finset.mul_sum, (W x).sum_one, mul_one]
          · intro x' _ hne; exact Finset.sum_eq_zero fun y _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun xy _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      convert this.symm using 1
      refine Finset.sum_congr rfl fun t _ => by simp
    · intro p _ hne; rw [if_neg]; intro h; exact hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hMI_id : mutualInfo (jointOfChannel PX idCh) = L := by
    rw [mutualInfo_eq_fst_sub_condEntropy]
    have hfst : (jointOfChannel PX idCh).fst = PX := by
      apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.fst, jointOfChannel]
      rw [← Finset.mul_sum, (idCh x).sum_one, mul_one]
    have hce : condEntropy (jointOfChannel PX idCh) = 0 := by
      have hm : jointOfChannel PX idCh = PX.map (fun x => (x, x)) := by
        apply ProbDist.ext_pmf; funext ⟨x, x'⟩; dsimp only [jointOfChannel, ProbDist.map, idCh]
        rw [Finset.sum_eq_single x]
        · by_cases h : x' = x
          · subst h; simp
          · simp [h, Ne.symm h]
        · intro y _ hne; rw [if_neg]; intro h; exact hne (congrArg Prod.fst h)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hm]; exact condEntropy_eq_zero_of_det PX id
    rw [hfst, hce, sub_zero]
  have hMI_const : mutualInfo (jointOfChannel PX constCh) = 0 := by
    rw [mutualInfo_eq_fst_sub_condEntropy]
    have hfst : (jointOfChannel PX constCh).fst = PX := by
      apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.fst, jointOfChannel]
      rw [← Finset.mul_sum, (constCh x).sum_one, mul_one]
    have hce : condEntropy (jointOfChannel PX constCh) = shannonEntropy PX := by
      have hm : jointOfChannel PX constCh = PX.map (fun x => (x, x₀)) := by
        apply ProbDist.ext_pmf; funext ⟨x, x'⟩; dsimp only [jointOfChannel, ProbDist.map, constCh]
        rw [Finset.sum_eq_single x]
        · by_cases h : x' = x₀
          · subst h; simp
          · simp [h, Ne.symm h]
        · intro y _ hne; rw [if_neg]; intro h; exact hne (congrArg Prod.fst h)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hm]
      let ι : Unit → X := fun _ => x₀
      have hι : Function.Injective ι := fun _ _ _ => Subsingleton.elim _ _
      have h1 := InfoTheory.Bridge.shannonEntropy_map_injective (PX.map (fun x => (x, ())))
        (f := fun p : X × Unit => (p.1, ι p.2)) (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Subsingleton.elim _ _))
      have h2 := condEntropy_const_unit PX id
      have hmap : PX.map (fun x => (x, x₀)) = (PX.map (fun x => (x, ()))).map (fun p => (p.1, ι p.2)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      unfold condEntropy at h2 ⊢
      rw [hmap, h1]
      have hsnd1 : ((PX.map (fun x => (x, ()))).map (fun p => (p.1, ι p.2))).snd = (PX.map (fun x => (x, ()))).snd.map ι := by
        rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
          InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsnd1, InfoTheory.Bridge.shannonEntropy_map_injective _ hι]
      simpa [map_id_eq] using h2
    rw [hfst, hce, sub_self]
  -- Define μ_k (for k ≥ rstar) and λ_k (for k ≤ rstar)
  let μ : Fin (s + 2) → ℝ := fun k =>
    if h : rstar.1 < k.1 then (τ k - τ rstar) / (L - τ rstar) else 0
  let lam : Fin (s + 2) → ℝ := fun k =>
    if h : k.1 < rstar.1 then τ k / τ rstar else 1
  have hμ_bounds : ∀ k : Fin (s + 2), 0 ≤ μ k ∧ μ k ≤ 1 := fun k => by
    dsimp only [μ]; split_ifs with h
    · have hlt1 : τ rstar < τ k := hτ_inc (Fin.mk_lt_mk.mpr h)
      have hle2 : τ k ≤ L := by dsimp only [L]; rw [← hτL]; exact hτ_inc.monotone (Fin.le_last k)
      have hden : 0 < L - τ rstar := by linarith
      exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hlam_bounds : ∀ k : Fin (s + 2), 0 ≤ lam k ∧ lam k ≤ 1 := fun k => by
    dsimp only [lam]; split_ifs with h
    · have hge0 : 0 ≤ τ k := by rw [← hτ0]; exact hτ_inc.monotone (Fin.zero_le k)
      have hlt : τ k < τ rstar := hτ_inc (Fin.mk_lt_mk.mpr h)
      have hden : 0 < τ rstar := by linarith
      exact ⟨div_nonneg hge0 hden.le, (div_le_one hden).mpr hlt.le⟩
    · exact ⟨zero_le_one, le_rfl⟩
  -- Backward transition channel `backK r : Channel (Ustar ⊕ X) (Ustar ⊕ X)` from stage (r+2) to stage (r+1)
  let backK : Fin s → Channel (Ustar ⊕ X) (Ustar ⊕ X) := fun r v =>
    let k : Fin (s + 2) := ⟨r.1 + 1, by omega⟩
    let kn : Fin (s + 2) := ⟨r.1 + 2, by omega⟩
    if h : rstar.1 ≤ k.1 then
      -- Upper / at-rstar regime: kn > rstar, so μ kn > 0; p = μ k / μ kn ∈ [0, 1]
      let p := μ k / μ kn
      have hp0 : 0 ≤ p := div_nonneg (hμ_bounds k).1 (hμ_bounds kn).1
      have hp1 : p ≤ 1 := by
        have hkn_gt : rstar.1 < kn.1 := by dsimp [k, kn] at h ⊢; omega
        have h1 : τ rstar < τ kn := hτ_inc (Fin.mk_lt_mk.mpr hkn_gt)
        have h2 : τ kn ≤ L := by dsimp only [L]; rw [← hτL]; exact hτ_inc.monotone (Fin.le_last kn)
        have hden : 0 < μ kn := by
          dsimp only [μ]; rw [dif_pos hkn_gt]
          exact div_pos (by linarith) (by linarith)
        rw [div_le_one hden]
        dsimp only [μ]; rw [dif_pos hkn_gt]
        split_ifs with hk
        · have h3 : τ k ≤ τ kn := hτ_inc.monotone (Fin.mk_le_mk.mpr (by omega))
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        · exact div_nonneg (by linarith) (by linarith)
      match v with
      | Sum.inl u =>
          { pmf := fun z => if z = Sum.inl u then 1 else 0
            nonneg := fun z => by split_ifs <;> norm_num
            sum_one := by simp }
      | Sum.inr x =>
          { pmf := fun z => match z with
              | Sum.inl u => (1 - p) * (Qstar x).pmf u
              | Sum.inr x' => if x' = x then p else 0
            nonneg := fun z => by cases z with
              | inl u => exact mul_nonneg (by linarith) ((Qstar x).nonneg u)
              | inr x' => dsimp only []; split_ifs <;> linarith
            sum_one := by
              rw [Fintype.sum_sum_type, ← Finset.mul_sum, (Qstar x).sum_one]
              simp }
    else if htop : kn.1 = s + 1 then
      -- Only happens when r = s - 1 and rstar = Fin.last (s + 1): input is Sum.inr x (stage s + 1 = X).
      match v with
      | Sum.inl _ =>
          { pmf := fun z => if z = Sum.inr x₀ then 1 else 0
            nonneg := fun z => by split_ifs <;> norm_num
            sum_one := by simp }
      | Sum.inr x =>
          sumMixChannel (lam k) (hlam_bounds k).1 (hlam_bounds k).2 Qstar constCh x
    else
      -- Below-rstar regime: k < rstar, kn ≤ rstar, kn ≤ s, so lam kn > 0; q = lam k / lam kn ∈ [0, 1]
      let q := lam k / lam kn
      have hq0 : 0 ≤ q := div_nonneg (hlam_bounds k).1 (hlam_bounds kn).1
      have hq1 : q ≤ 1 := by
        have hk_lt : k.1 < rstar.1 := by omega
        have hden : 0 < lam kn := by
          dsimp only [lam]; split_ifs with hkn
          · have h1 : 0 < τ kn := by rw [← hτ0]; exact hτ_inc (Fin.mk_lt_mk.mpr (by dsimp [kn]; omega))
            have h2 : τ kn < τ rstar := hτ_inc (Fin.mk_lt_mk.mpr hkn)
            exact div_pos h1 (by linarith)
          · norm_num
        rw [div_le_one hden]
        dsimp only [lam]; rw [dif_pos hk_lt]
        split_ifs with hkn
        · have h1 : 0 < τ kn := by rw [← hτ0]; exact hτ_inc (Fin.mk_lt_mk.mpr (by dsimp [kn]; omega))
          have h2 : τ kn < τ rstar := hτ_inc (Fin.mk_lt_mk.mpr hkn)
          have h3 : τ k ≤ τ kn := hτ_inc.monotone (Fin.mk_le_mk.mpr (by omega))
          exact div_le_div_of_nonneg_right h3 (by linarith)
        · have h1 : τ k < τ rstar := hτ_inc (Fin.mk_lt_mk.mpr hk_lt)
          have h0 : 0 ≤ τ k := by rw [← hτ0]; exact hτ_inc.monotone (Fin.zero_le k)
          exact (div_le_one (by linarith)).mpr h1.le
      match v with
      | Sum.inl u =>
          { pmf := fun z => match z with
              | Sum.inl u' => if u' = u then q else 0
              | Sum.inr x' => if x' = x₀ then 1 - q else 0
            nonneg := fun z => by cases z with
              | inl u' => dsimp only []; split_ifs <;> linarith
              | inr x' => dsimp only []; split_ifs <;> linarith
            sum_one := by rw [Fintype.sum_sum_type]; simp }
      | Sum.inr _ =>
          { pmf := fun z => if z = Sum.inr x₀ then 1 else 0
            nonneg := fun z => by split_ifs <;> norm_num
            sum_one := by simp }
  -- Target marginal channel at stage k (for 1 ≤ k ≤ s)
  let targetCh : Fin (s + 2) → Channel X (Ustar ⊕ X) := fun k =>
    if rstar.1 ≤ k.1 then
      sumMixChannel (1 - μ k) (by linarith [(hμ_bounds k).2]) (by linarith [(hμ_bounds k).1]) Qstar idCh
    else
      sumMixChannel (lam k) (hlam_bounds k).1 (hlam_bounds k).2 Qstar constCh
  -- Prove backwardChainLaw equals targetCh by induction on d = s - 1 - r
  have hlaw : ∀ (d : ℕ) (hd : d < s) (x : X),
      backwardChainLaw s Sum.inr backK x d hd = targetCh ⟨s - d, by omega⟩ x := by
    intro d
    induction d with
    | zero =>
      intro hd x
      apply ProbDist.ext_pmf; funext z
      dsimp only [backwardChainLaw, backK, targetCh, sumMixChannel, idCh, constCh]
      have hk_eq : (⟨s - 1 + 1, by omega⟩ : Fin (s + 2)) = ⟨s, by omega⟩ := by ext; dsimp; omega
      have hkn_eq : (⟨s - 1 + 2, by omega⟩ : Fin (s + 2)) = Fin.last (s + 1) := by ext; dsimp [Fin.last]; omega
      by_cases h : rstar.1 ≤ s
      · have h' : rstar.1 ≤ (⟨s - 1 + 1, by omega⟩ : Fin (s + 2)).1 := by dsimp; omega
        rw [dif_pos h', if_pos (show rstar.1 ≤ (⟨s - 0, by omega⟩ : Fin (s + 2)).1 by dsimp; omega)]
        have hμ_last : μ (⟨s - 1 + 2, by omega⟩ : Fin (s + 2)) = 1 := by
          rw [hkn_eq]; dsimp only [μ]
          have hlt : rstar.1 < (Fin.last (s + 1)).1 := by dsimp [Fin.last]; omega
          rw [dif_pos hlt, hτL]
          have h1 : τ rstar < L := by dsimp only [L]; rw [← hτL]; exact hτ_inc (Fin.mk_lt_mk.mpr hlt)
          exact div_self (by linarith)
        dsimp only []
        rw [hμ_last, div_one]
        dsimp only [sumMixChannel, idCh]
        have hidx : (⟨s - 1 + 1, by omega⟩ : Fin (s + 2)) = ⟨s - 0, by omega⟩ := by ext; dsimp; omega
        cases z with
        | inl u => simp [hidx]
        | inr x' => by_cases hx : x' = x <;> simp [hx, hidx]
      · have h' : ¬(rstar.1 ≤ (⟨s - 1 + 1, by omega⟩ : Fin (s + 2)).1) := by dsimp; omega
        have htop : (⟨s - 1 + 2, by omega⟩ : Fin (s + 2)).1 = s + 1 := by dsimp; omega
        rw [dif_neg h', dif_pos htop, if_neg (show ¬(rstar.1 ≤ (⟨s - 0, by omega⟩ : Fin (s + 2)).1) by dsimp; omega)]
        dsimp only [sumMixChannel, constCh]
        have hidx : (⟨s - 1 + 1, by omega⟩ : Fin (s + 2)) = ⟨s - 0, by omega⟩ := by ext; dsimp; omega
        cases z with
        | inl u => simp [hidx]
        | inr x' => simp [hidx]
    | succ d ih =>
      intro hd x
      apply ProbDist.ext_pmf; funext z
      dsimp only [backwardChainLaw]
      rw [ih (by omega) x]
      let k : Fin (s + 2) := ⟨s - (d + 1), by omega⟩
      let kn : Fin (s + 2) := ⟨s - d, by omega⟩
      have hk_eq : (⟨s - 1 - (d + 1) + 1, by omega⟩ : Fin (s + 2)) = k := by ext; dsimp [k]; omega
      have hkn_eq : (⟨s - 1 - (d + 1) + 2, by omega⟩ : Fin (s + 2)) = kn := by ext; dsimp [kn]; omega
      have hkn_ne_top : ¬(kn.1 = s + 1) := by dsimp [kn]; omega
      have hback_eq : ∀ v : Ustar ⊕ X,
          (backK ⟨s - 1 - (d + 1), by omega⟩ v).pmf z =
          (if rstar.1 ≤ k.1 then
            match v with
            | Sum.inl u => if z = Sum.inl u then 1 else 0
            | Sum.inr x' => match z with
              | Sum.inl u => (1 - μ k / μ kn) * (Qstar x').pmf u
              | Sum.inr x'' => if x'' = x' then μ k / μ kn else 0
          else
            match v with
            | Sum.inl u => match z with
              | Sum.inl u' => if u' = u then lam k / lam kn else 0
              | Sum.inr x' => if x' = x₀ then 1 - lam k / lam kn else 0
            | Sum.inr _ => if z = Sum.inr x₀ then 1 else 0) := fun v => by
        dsimp only [backK]
        have hk_val : (⟨s - 1 - (d + 1) + 1, by omega⟩ : Fin (s + 2)) = k := hk_eq
        have hkn_val : (⟨s - 1 - (d + 1) + 2, by omega⟩ : Fin (s + 2)) = kn := hkn_eq
        by_cases hk : rstar.1 ≤ k.1
        · have hk1 : rstar.1 ≤ s - 1 - (d + 1) + 1 := by dsimp [k] at hk; omega
          rw [dif_pos hk1, if_pos hk]
          cases v <;> cases z <;> simp [hk_val, hkn_val]
        · have hk1 : ¬(rstar.1 ≤ s - 1 - (d + 1) + 1) := by dsimp [k] at hk; omega
          have hkn1 : ¬(s - 1 - (d + 1) + 2 = s + 1) := by omega
          rw [dif_neg hk1, dif_neg hkn1, if_neg hk]
          cases v <;> cases z <;> simp [hk_val, hkn_val]
      simp_rw [hback_eq]
      dsimp only [targetCh, sumMixChannel, idCh, constCh]
      have hkn_val : kn.1 = s - d := rfl
      by_cases hk : rstar.1 ≤ k.1
      · have hk_val : rstar.1 ≤ s - (d + 1) := hk
        have hkn : rstar.1 ≤ s - d := by dsimp [k] at hk; omega
        have hkn_gt : rstar.1 < kn.1 := by dsimp [k, kn] at hk ⊢; omega
        have hμkn_pos : 0 < μ kn := by
          dsimp only [μ]; rw [dif_pos hkn_gt]
          have h1 : τ rstar < τ kn := hτ_inc (Fin.mk_lt_mk.mpr hkn_gt)
          have h2 : τ kn ≤ L := by dsimp only [L]; rw [← hτL]; exact hτ_inc.monotone (Fin.le_last kn)
          exact div_pos (by linarith) (by linarith)
        simp only [if_pos hk, if_pos hk_val, if_pos hkn]
        rw [Fintype.sum_sum_type]
        cases z with
        | inl u =>
          have hS1' : ∑ u' : Ustar, (1 - μ kn) * (Qstar x).pmf u' * (if (Sum.inl u : Ustar ⊕ X) = Sum.inl u' then (1 : ℝ) else 0) =
              (1 - μ kn) * (Qstar x).pmf u := by
            rw [Finset.sum_eq_single u]
            · simp
            · intro u' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hS2 : ∑ x' : X, (1 - (1 - μ kn)) * (if x' = x then (1 : ℝ) else 0) * ((1 - μ k / μ kn) * (Qstar x').pmf u) =
              μ kn * (1 - μ k / μ kn) * (Qstar x).pmf u := by
            rw [Finset.sum_eq_single x]
            · simp; ring
            · intro x' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          trans ((1 - μ kn) * (Qstar x).pmf u + μ kn * (1 - μ k / μ kn) * (Qstar x).pmf u)
          · refine congrArg₂ (· + ·) ?_ ?_
            · convert hS1' using 1; refine Finset.sum_congr rfl fun u' _ => by simp [sumMixChannel, kn]
            · convert hS2 using 1; refine Finset.sum_congr rfl fun x' _ => by simp [sumMixChannel, kn]
          · simp only [sumMixChannel, k]
            have hmul : μ kn * (1 - μ ⟨s - (d + 1), by omega⟩ / μ kn) = μ kn - μ ⟨s - (d + 1), by omega⟩ := by
              rw [mul_sub, mul_one, mul_div_cancel₀ _ hμkn_pos.ne']
            rw [hmul]; ring
        | inr x' =>
          have hS1 : ∑ u' : Ustar, (1 - μ kn) * (Qstar x).pmf u' * (if (Sum.inr x' : Ustar ⊕ X) = Sum.inl u' then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp
          have hS2 : ∑ x'' : X, (1 - (1 - μ kn)) * (if x'' = x then (1 : ℝ) else 0) * (if x' = x'' then μ k / μ kn else 0) =
              if x' = x then μ k else 0 := by
            rw [Finset.sum_eq_single x]
            · by_cases hx : x' = x
              · simp [hx, mul_div_cancel₀ _ hμkn_pos.ne']
              · simp [hx]
            · intro x'' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          trans ((0 : ℝ) + if x' = x then μ k else 0)
          · refine congrArg₂ (· + ·) ?_ ?_
            · convert hS1 using 1; refine Finset.sum_congr rfl fun u' _ => by simp [sumMixChannel, kn]
            · convert hS2 using 1; refine Finset.sum_congr rfl fun x'' _ => by simp [sumMixChannel, kn]
          · simp only [zero_add, sumMixChannel, k]; by_cases hx : x' = x <;> simp [hx]
      · -- k < rstar, so kn ≤ rstar
        have hk_val : ¬(rstar.1 ≤ s - (d + 1)) := hk
        simp only [if_neg hk, if_neg hk_val]
        have hkn_le : kn.1 ≤ rstar.1 := by dsimp [k, kn] at hk ⊢; omega
        have hlam_pos : 0 < lam kn := by
          dsimp only [lam]; split_ifs with hkn'
          · have h1 : 0 < τ kn := by rw [← hτ0]; exact hτ_inc (Fin.mk_lt_mk.mpr (by dsimp [kn]; omega))
            have h2 : τ kn < τ rstar := hτ_inc (Fin.mk_lt_mk.mpr hkn')
            exact div_pos h1 (by linarith)
          · norm_num
        have hprev_inl : ∀ u' : Ustar,
            (if rstar.1 ≤ kn.1 then (1 - μ kn) * (Qstar x).pmf u' else lam kn * (Qstar x).pmf u') =
            lam kn * (Qstar x).pmf u' := fun u' => by
          by_cases hkn : rstar.1 ≤ kn.1
          · rw [if_pos hkn]
            have hμ0 : μ kn = 0 := by dsimp only [μ]; rw [dif_neg (by omega)]
            have hl1 : lam kn = 1 := by dsimp only [lam]; rw [dif_neg (by omega)]
            rw [hμ0, hl1]; ring
          · rw [if_neg hkn]
        have hprev_inr_sum : ∑ x' : X,
            (if rstar.1 ≤ kn.1 then (1 - (1 - μ kn)) * (if x' = x then (1 : ℝ) else 0)
             else (1 - lam kn) * (if x' = x₀ then 1 else 0)) = 1 - lam kn := by
          by_cases hkn : rstar.1 ≤ kn.1
          · have hμ0 : μ kn = 0 := by dsimp only [μ]; rw [dif_neg (by omega)]
            have hl1 : lam kn = 1 := by dsimp only [lam]; rw [dif_neg (by omega)]
            simp [hkn, hμ0, hl1]
          · simp [hkn]
        rw [Fintype.sum_sum_type]
        cases z with
        | inl u =>
          have hS1 : ∑ u' : Ustar,
              (if rstar.1 ≤ kn.1 then (1 - μ kn) * (Qstar x).pmf u' else lam kn * (Qstar x).pmf u') *
              (if u = u' then lam k / lam kn else 0) = lam k * (Qstar x).pmf u := by
            simp_rw [hprev_inl]
            rw [Finset.sum_eq_single u]
            · simp only [↓reduceIte]
              calc lam kn * (Qstar x).pmf u * (lam k / lam kn)
                  = lam kn * (lam k / lam kn) * (Qstar x).pmf u := by ring
                _ = lam k * (Qstar x).pmf u := by rw [mul_div_cancel₀ _ hlam_pos.ne']
            · intro u' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hS2 : ∑ x' : X,
              (if rstar.1 ≤ kn.1 then (1 - (1 - μ kn)) * (if x' = x then (1 : ℝ) else 0)
               else (1 - lam kn) * (if x' = x₀ then 1 else 0)) *
              (if (Sum.inl u : Ustar ⊕ X) = Sum.inr x₀ then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp
          trans (lam k * (Qstar x).pmf u + 0)
          · refine congrArg₂ (· + ·) ?_ ?_
            · convert hS1 using 1; refine Finset.sum_congr rfl fun u' _ => by by_cases hkn : rstar.1 ≤ kn.1 <;> simp [sumMixChannel, kn, hkn]
            · convert hS2 using 1; refine Finset.sum_congr rfl fun x' _ => by by_cases hkn : rstar.1 ≤ kn.1 <;> simp [sumMixChannel, kn, hkn]
          · simp [sumMixChannel, k]
        | inr x' =>
          have hS1 : ∑ u' : Ustar,
              (if rstar.1 ≤ kn.1 then (1 - μ kn) * (Qstar x).pmf u' else lam kn * (Qstar x).pmf u') *
              (if x' = x₀ then 1 - lam k / lam kn else 0) =
              lam kn * (if x' = x₀ then 1 - lam k / lam kn else 0) := by
            simp_rw [hprev_inl, ← Finset.sum_mul, ← Finset.mul_sum, (Qstar x).sum_one, mul_one]
          have hS2 : ∑ x'' : X,
              (if rstar.1 ≤ kn.1 then (1 - (1 - μ kn)) * (if x'' = x then (1 : ℝ) else 0)
               else (1 - lam kn) * (if x'' = x₀ then 1 else 0)) *
              (if (Sum.inr x' : Ustar ⊕ X) = Sum.inr x₀ then (1 : ℝ) else 0) =
              (1 - lam kn) * (if x' = x₀ then 1 else 0) := by
            rw [← Finset.sum_mul, hprev_inr_sum]
            by_cases hx : x' = x₀ <;> simp [hx]
          trans (lam kn * (if x' = x₀ then 1 - lam k / lam kn else 0) + (1 - lam kn) * (if x' = x₀ then 1 else 0))
          · refine congrArg₂ (· + ·) ?_ ?_
            · convert hS1 using 1; refine Finset.sum_congr rfl fun u' _ => by by_cases hkn : rstar.1 ≤ kn.1 <;> simp [sumMixChannel, kn, hkn]
            · convert hS2 using 1; refine Finset.sum_congr rfl fun x'' _ => by by_cases hkn : rstar.1 ≤ kn.1 <;> simp [sumMixChannel, kn, hkn]
          · simp only [sumMixChannel, k]
            by_cases hx : x' = x₀
            · simp only [hx, ↓reduceIte]
              have hmul : lam kn * (lam k / lam kn) = lam k := mul_div_cancel₀ _ hlam_pos.ne'
              nlinarith
            · simp [hx]
  -- Construct the NestedChain C with uniform alphabet Ustar ⊕ X!
  let K_all : Channel X (Fin s → Ustar ⊕ X) := backwardChainChannel s Sum.inr backK
  let C : NestedChain P s :=
    { U := fun _ => Ustar ⊕ X
      instFin := fun _ => inferInstance
      joint := coupleAux P K_all
      margXY := coupleAux_marg P K_all
      markovY := by
        have hid : (fun t : (Fin s → Ustar ⊕ X) × X × (∀ j : Fin 3, Fin3Out (Option X) (Option X) Y j) => (t.1, t.2.1, t.2.2)) = id := rfl
        rw [hid, map_id_eq]; exact coupleAux_isMarkovChain P K_all
      markovStep := fun r => backwardChain_markovStep P s Sum.inr backK r }
  -- Helper: marginal of (U_r, X) for intermediate r : Fin s
  have hmarg_UX : ∀ (r : Fin s),
      C.joint.map (fun t => (t.1 r, t.2.1)) =
        (jointOfChannel PX (targetCh ⟨r.1 + 1, by omega⟩)).map Prod.swap := by
    intro r
    apply ProbDist.ext_pmf; funext ⟨z, x⟩
    dsimp only [C, ProbDist.map, coupleAux, jointOfChannel]
    have hlaw_r : (K_all x).map (fun u => u r) = targetCh ⟨r.1 + 1, by omega⟩ x := by
      have hd : s - 1 - r.1 < s := by omega
      have h1 := backwardChain_marginal s Sum.inr backK x (s - 1 - r.1) hd
      rw [hlaw (s - 1 - r.1) hd x] at h1
      have hidx1 : (⟨s - 1 - (s - 1 - r.1), by omega⟩ : Fin s) = r := by ext; dsimp; omega
      have hidx2 : (⟨s - (s - 1 - r.1), by omega⟩ : Fin (s + 2)) = ⟨r.1 + 1, by omega⟩ := by ext; dsimp; omega
      rw [hidx1, hidx2] at h1; exact h1
    have hrhs : (∑ p : X × (Ustar ⊕ X),
        if p.swap = (z, x) then PX.pmf p.1 * (targetCh ⟨r.1 + 1, by omega⟩ p.1).pmf p.2 else 0) =
        PX.pmf x * (targetCh ⟨r.1 + 1, by omega⟩ x).pmf z := by
      rw [Finset.sum_eq_single (x, z)]
      · simp
      · intro p _ hne; rw [if_neg]; intro h; exact hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      · intro h; exact absurd (Finset.mem_univ _) h
    trans (PX.pmf x * (targetCh ⟨r.1 + 1, by omega⟩ x).pmf z)
    · rw [← hlaw_r]; dsimp only [ProbDist.map]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · have hPXx : PX.pmf x = ∑ y, P.pmf (x, y) := by
          rw [← hPX]; rfl
        rw [hPXx, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u r = z <;> simp [hu]
      · intro x' _ hne; exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun u _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · convert hrhs.symm using 1
      refine Finset.sum_congr rfl fun p _ => by simp
  have hmi_inj : ∀ {α₁ α₂ β : Type} [Fintype α₁] [Fintype α₂] [Fintype β]
      (D : ProbDist (α₁ × β)) (ι : α₁ → α₂) (hι : Function.Injective ι),
      mutualInfo (D.map (fun p => (ι p.1, p.2))) = mutualInfo D := fun D ι hι => by
    unfold mutualInfo
    have hsh := InfoTheory.Bridge.shannonEntropy_map_injective D
      (f := fun p : _ × _ => (ι p.1, p.2)) (fun _ _ h => Prod.ext (hι (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    have hfst : (D.map (fun p => (ι p.1, p.2))).fst = D.fst.map ι := by
      rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
    have hsnd : (D.map (fun p => (ι p.1, p.2))).snd = D.snd := by
      rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hsh, hfst, hsnd, InfoTheory.Bridge.shannonEntropy_map_injective _ hι]
  refine ⟨C, fun _ => by simp [C], fun r => ?_, ?_⟩
  · -- Prove I(C.stageVal r; X) = τ r
    by_cases h0 : r.1 = 0
    · have hr0 : r = 0 := by ext; exact h0
      subst hr0; rw [hτ0]
      let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
      rw [mutualInfo_comm', mutualInfo_eq_fst_sub_condEntropy]
      have hsw : (C.joint.map (fun t => (C.stageVal 0 t, t.2.1))).map Prod.swap =
          C.joint.map (fun t => (t.2.1, C.stageVal 0 t)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsw]
      have hce := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) (Equiv.refl _) e0
      rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map,
        InfoTheory.Bridge.map_comp_eq] at hce
      rw [← hce, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      exact sub_self _
    · by_cases hs' : r.1 ≤ s
      · let ri : Fin s := ⟨r.1 - 1, by omega⟩
        let eR : C.stageType r ≃ Ustar ⊕ X := Equiv.cast (by unfold NestedChain.stageType C; rw [dif_neg h0, dif_pos hs'])
        have hval : ∀ t, eR (C.stageVal r t) = t.1 ri := fun t => by
          apply eq_of_heq; dsimp only [eR, Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
          unfold NestedChain.stageVal; rw [dif_neg h0]; dsimp only [eq_mpr_eq_cast, id_eq]
          refine (cast_heq _ _).trans ?_; split_ifs; exact cast_heq _ _
        have hmi_eq : mutualInfo (C.joint.map (fun t => (C.stageVal r t, t.2.1))) =
            mutualInfo (jointOfChannel PX (targetCh r)) := by
          have h1 : (C.joint.map (fun t => (C.stageVal r t, t.2.1))).map (fun p => (eR p.1, p.2)) =
              (jointOfChannel PX (targetCh r)).map Prod.swap := by
            rw [InfoTheory.Bridge.map_comp_eq]
            have hfun : (fun p : C.stageType r × X => (eR p.1, p.2)) ∘ (fun t => (C.stageVal r t, t.2.1)) =
                fun t => (t.1 ri, t.2.1) := funext fun t => Prod.ext (hval t) rfl
            rw [hfun, hmarg_UX ri]
            have hidx : (⟨ri.1 + 1, by omega⟩ : Fin (s + 2)) = r := by ext; dsimp [ri]; omega
            rw [hidx]
          rw [← hmi_inj _ eR eR.injective, h1, ← mutualInfo_comm']
        rw [hmi_eq]
        dsimp only [targetCh]
        split_ifs with hr
        · rw [mutualInfo_sumMixChannel, hMI_Qstar, hMI_id]
          by_cases hgt : rstar.1 < r.1
          · dsimp only [μ]; rw [dif_pos hgt]
            have h1 : τ rstar < τ r := hτ_inc (Fin.mk_lt_mk.mpr hgt)
            have h2 : τ r ≤ L := by dsimp only [L]; rw [← hτL]; exact hτ_inc.monotone (Fin.le_last r)
            have hden : L - τ rstar ≠ 0 := by linarith
            field_simp [hden]; ring
          · have heq : r = rstar := by ext; omega
            subst heq; dsimp only [μ]; rw [dif_neg (lt_irrefl _)]; ring
        · rw [mutualInfo_sumMixChannel, hMI_Qstar, hMI_const]
          have hlt : r.1 < rstar.1 := by omega
          dsimp only [lam]; rw [dif_pos hlt]
          have h1 : 0 ≤ τ r := by rw [← hτ0]; exact hτ_inc.monotone (Fin.zero_le r)
          have h2 : τ r < τ rstar := hτ_inc (Fin.mk_lt_mk.mpr hlt)
          have hden : τ rstar ≠ 0 := by linarith
          field_simp [hden]; ring
      · have hrL : r = Fin.last (s + 1) := by ext; dsimp [Fin.last]; omega
        subst hrL; rw [hτL]
        let eX : C.stageType (Fin.last (s + 1)) ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp [Fin.last])
        have hval : ∀ t, eX (C.stageVal (Fin.last (s + 1)) t) = t.2.1 := fun t => by
          have hnotle : ¬((Fin.last (s + 1)).1 ≤ s) := by simp [Fin.last]
          apply eq_of_heq; dsimp only [eX, Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
          unfold NestedChain.stageVal; rw [dif_neg (by simp [Fin.last])]; dsimp only [eq_mpr_eq_cast, id_eq]
          refine (cast_heq _ _).trans ?_; split_ifs; exact cast_heq _ _
        have hm : (C.joint.map (fun t => (C.stageVal (Fin.last (s + 1)) t, t.2.1))).map (fun p => (eX p.1, p.2)) =
            PX.map (fun x => (x, x)) := by
          rw [InfoTheory.Bridge.map_comp_eq]
          have hfun : (fun p : C.stageType (Fin.last (s + 1)) × X => (eX p.1, p.2)) ∘
              (fun t => (C.stageVal (Fin.last (s + 1)) t, t.2.1)) =
              (fun x => (x, x)) ∘ Prod.fst ∘ Prod.snd := funext fun t => Prod.ext (hval t) rfl
          rw [hfun, ← InfoTheory.Bridge.map_comp_eq, ← InfoTheory.Bridge.map_comp_eq, C.margXY, ← fst_eq_map, hPX]
        rw [← hmi_inj _ eX eX.injective, hm, mutualInfo_eq_fst_sub_condEntropy, map_pair_fst]
        change shannonEntropy (PX.map id) - condEntropy (PX.map (fun ω => (id ω, ω))) = shannonEntropy PX
        rw [map_id_eq, condEntropy_eq_zero_of_det PX id, sub_zero]
  · -- Prove I(C.stageVal rstar; Y) = I(U*; Y)
    by_cases h0 : rstar.1 = 0
    · have hr0 : rstar = 0 := by ext; exact h0
      subst hr0
      have hlhs : mutualInfo (C.joint.map (fun t => (C.stageVal 0 t, (t.2.2 2 : Y)))) = 0 := by
        let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
        rw [mutualInfo_comm', mutualInfo_eq_fst_sub_condEntropy]
        have hsw : (C.joint.map (fun t => (C.stageVal 0 t, (t.2.2 2 : Y)))).map Prod.swap =
            C.joint.map (fun t => ((t.2.2 2 : Y), C.stageVal 0 t)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hsw]
        have hce := condEntropy_map_prodCongr (C.joint.map (fun t => ((t.2.2 2 : Y), C.stageVal 0 t))) (Equiv.refl _) e0
        rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map,
          InfoTheory.Bridge.map_comp_eq] at hce
        change shannonEntropy (C.joint.map (fun t => ((t.2.2 2 : Y), C.stageVal 0 t))).fst -
            condEntropy (C.joint.map (fun t => ((t.2.2 2 : Y), C.stageVal 0 t))) = 0
        rw [← hce, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        exact sub_self _
      rw [hlhs, mutualInfo_zero_of_markov_zero PX W Qstar (htstar.symm.trans hτ0)]
    · by_cases hs' : rstar.1 ≤ s
      · let ri : Fin s := ⟨rstar.1 - 1, by omega⟩
        let eR : C.stageType rstar ≃ Ustar ⊕ X := Equiv.cast (by unfold NestedChain.stageType C; rw [dif_neg h0, dif_pos hs'])
        have hval : ∀ t, eR (C.stageVal rstar t) = t.1 ri := fun t => by
          apply eq_of_heq; dsimp only [eR, Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
          unfold NestedChain.stageVal; rw [dif_neg h0]; dsimp only [eq_mpr_eq_cast, id_eq]
          refine (cast_heq _ _).trans ?_; split_ifs; exact cast_heq _ _
        have hlaw_ri : ∀ x : X, (K_all x).map (fun u => u ri) = (Qstar x).map Sum.inl := fun x => by
          have hd : s - 1 - ri.1 < s := by omega
          have h1 := backwardChain_marginal s Sum.inr backK x (s - 1 - ri.1) hd
          rw [hlaw (s - 1 - ri.1) hd x] at h1
          have hidx1 : (⟨s - 1 - (s - 1 - ri.1), by omega⟩ : Fin s) = ri := by ext; dsimp; omega
          have hidx2 : (⟨s - (s - 1 - ri.1), by omega⟩ : Fin (s + 2)) = rstar := by ext; dsimp [ri]; omega
          rw [hidx1, hidx2] at h1; rw [h1]
          apply ProbDist.ext_pmf; funext z
          dsimp only [targetCh]
          rw [if_pos le_rfl]
          dsimp only [sumMixChannel, ProbDist.map]
          have hμ0 : μ rstar = 0 := by dsimp only [μ]; rw [dif_neg (lt_irrefl _)]
          cases z with
          | inl u => simp [hμ0]
          | inr x' => simp [hμ0]
        let getY : (∀ j : Fin 3, Fin3Out (Option X) (Option X) Y j) → Y := fun ys => ys 2
        let D_CY : ProbDist (C.stageType rstar × Y) := C.joint.map (fun t => (C.stageVal rstar t, getY t.2.2))
        let D_UY : ProbDist (Ustar × Y) := (coupleAux (jointOfChannel PX W) Qstar).map (fun t => (t.1, t.2.2))
        have hUY : D_CY.map (fun p => (eR p.1, p.2)) = D_UY.map (fun p => (Sum.inl p.1, p.2)) := by
          dsimp only [D_CY, D_UY]
          rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          apply ProbDist.ext_pmf; funext ⟨z, y⟩
          have hpmfL : (C.joint.map ((fun p : C.stageType rstar × Y => (eR p.1, p.2)) ∘
              fun t => (C.stageVal rstar t, getY t.2.2))).pmf (z, y) =
              ∑ t : (Fin s → Ustar ⊕ X) × X × (∀ j : Fin 3, Fin3Out (Option X) (Option X) Y j),
                if (eR (C.stageVal rstar t), getY t.2.2) = (z, y) then P.pmf (t.2.1, t.2.2) * (K_all t.2.1).pmf t.1 else 0 := by
            dsimp only [ProbDist.map, Function.comp_apply]
            refine Finset.sum_congr rfl fun t _ => by simp [C, coupleAux]
          have hpmfR : ((coupleAux (jointOfChannel PX W) Qstar).map ((fun p : Ustar × Y => (Sum.inl p.1, p.2)) ∘
              fun t => (t.1, t.2.2))).pmf (z, y) =
              ∑ t : Ustar × X × Y,
                if (Sum.inl t.1, t.2.2) = (z, y) then (jointOfChannel PX W).pmf (t.2.1, t.2.2) * (Qstar t.2.1).pmf t.1 else 0 := by
            dsimp only [ProbDist.map, coupleAux, Function.comp_apply]
            refine Finset.sum_congr rfl fun t _ => by simp
          rw [hpmfL, hpmfR]
          have hlhs : ∑ t : (Fin s → Ustar ⊕ X) × X × (∀ j : Fin 3, Fin3Out (Option X) (Option X) Y j),
              (if (eR (C.stageVal rstar t), getY t.2.2) = (z, y) then P.pmf (t.2.1, t.2.2) * (K_all t.2.1).pmf t.1 else 0) =
              ∑ x : X, (jointOfChannel PX W).pmf (x, y) * ((Qstar x).map Sum.inl).pmf z := by
            simp_rw [hval]
            rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hinner : ∀ ys : ∀ j : Fin 3, Fin3Out (Option X) (Option X) Y j,
                ∑ u : Fin s → Ustar ⊕ X,
                  (if (u ri, getY ys) = (z, y) then P.pmf (x, ys) * (K_all x).pmf u else 0) =
                (if getY ys = y then P.pmf (x, ys) else 0) * ((K_all x).map (fun u => u ri)).pmf z := fun ys => by
              by_cases hy : getY ys = y
              · rw [if_pos hy]; dsimp only [ProbDist.map]; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => ?_
                by_cases hu : u ri = z
                · rw [if_pos (Prod.ext hu hy), if_pos hu]
                · rw [if_neg (fun h => hu (Prod.mk.inj h).1), if_neg hu, mul_zero]
              · rw [if_neg hy, zero_mul]
                exact Finset.sum_eq_zero fun u _ => by rw [if_neg (fun h => hy (Prod.mk.inj h).2)]
            simp_rw [hinner, ← Finset.sum_mul, hlaw_ri x]
            congr 1
            have hP2' : P.map (fun t => (t.1, getY t.2)) = jointOfChannel PX W := hP2
            have hpmf := congrArg (fun d => d.pmf (x, y)) hP2'
            dsimp only [ProbDist.map] at hpmf
            rw [← hpmf, Fintype.sum_prod_type, Finset.sum_eq_single x]
            · refine Finset.sum_congr rfl fun ys _ => by by_cases hy : getY ys = y <;> simp [hy]
            · intro x' _ hne; exact Finset.sum_eq_zero fun ys _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hrhs : ∑ t : Ustar × X × Y,
              (if (Sum.inl t.1, t.2.2) = (z, y) then (jointOfChannel PX W).pmf (t.2.1, t.2.2) * (Qstar t.2.1).pmf t.1 else 0) =
              ∑ x : X, (jointOfChannel PX W).pmf (x, y) * ((Qstar x).map Sum.inl).pmf z := by
            rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single y]
            · dsimp only [ProbDist.map]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by
                by_cases hu : (Sum.inl u : Ustar ⊕ X) = z <;> simp [hu]
            · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          exact hlhs.trans hrhs.symm
        change mutualInfo D_CY = mutualInfo D_UY
        rw [← hmi_inj D_CY eR eR.injective, hUY, hmi_inj D_UY (Sum.inl : Ustar → Ustar ⊕ X) Sum.inl_injective]
      · have hrL : rstar = Fin.last (s + 1) := by ext; dsimp [Fin.last]; omega
        subst hrL
        let eX : C.stageType (Fin.last (s + 1)) ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp [Fin.last])
        have hval : ∀ t, eX (C.stageVal (Fin.last (s + 1)) t) = t.2.1 := fun t => by
          have hnotle : ¬((Fin.last (s + 1)).1 ≤ s) := by simp [Fin.last]
          apply eq_of_heq; dsimp only [eX, Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
          unfold NestedChain.stageVal; rw [dif_neg (by simp [Fin.last])]; dsimp only [eq_mpr_eq_cast, id_eq]
          refine (cast_heq _ _).trans ?_; split_ifs; exact cast_heq _ _
        let getY : (∀ j : Fin 3, Fin3Out (Option X) (Option X) Y j) → Y := fun ys => ys 2
        let D_CY : ProbDist (C.stageType (Fin.last (s + 1)) × Y) :=
          C.joint.map (fun t => (C.stageVal (Fin.last (s + 1)) t, getY t.2.2))
        have hXY : D_CY.map (fun p => (eX p.1, p.2)) = jointOfChannel PX W := by
          have hP2' : P.map (fun t => (t.1, getY t.2)) = jointOfChannel PX W := hP2
          rw [← hP2']; dsimp only [D_CY]
          rw [InfoTheory.Bridge.map_comp_eq]
          have h1 : C.joint.map ((fun p : C.stageType (Fin.last (s + 1)) × Y => (eX p.1, p.2)) ∘
              fun t => (C.stageVal (Fin.last (s + 1)) t, getY t.2.2)) =
              (C.joint.map Prod.snd).map (fun xy => (xy.1, getY xy.2)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; congr 1; funext t; exact Prod.ext (hval t) rfl
          rw [h1, C.margXY]
        change mutualInfo D_CY = mutualInfo ((coupleAux (jointOfChannel PX W) Qstar).map (fun t => (t.1, t.2.2)))
        rw [← hmi_inj D_CY eX eX.injective, hXY]
        exact mutualInfo_eq_of_full_info PX W Qstar (htstar.symm.trans hτL)

end InfoTheory.PaperProofs.FourSourceEntropyBinning
