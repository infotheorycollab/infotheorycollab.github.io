import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.StreamingCut

/-!
# Greedy Two-Bin Partitioning (Proposition 1) and Two-Slope MGF Bound (Theorem 3)

This module proves:
1. **Proposition 1** (`prop_greedy`): Sorting positive weights in nonincreasing order and
   assigning each element sequentially to the lighter of two bins yields:
   (i) `h(u) ≥ 1/2` for every `u ∈ M`, and
   (ii) singleton isolation whenever `q_u > ∑_{v ≠ u} q_v`.
The stopped moment estimate using these invariants is in Moment.lean.
-/

namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport

open Real
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### 1. Valid Cut Rules and Proposition 1 (Greedy Two-Bin Partitioning) -/

/-- A cut rule assigns a bipartition `cut : M → Bool` to any positive vertex weights `w : M → ℝ`
satisfying both the half-cut property and automatic singleton isolation. -/
def IsValidCut {M : Type*} [Fintype M] [DecidableEq M] (w : M → ℝ) (cut : M → Bool) : Prop :=
  (∀ u : M, (∑ v ∈ Finset.univ.erase u, w v) / 2 ≤
    ∑ v ∈ Finset.univ.erase u, if cut u ≠ cut v then w v else 0) ∧
  (∀ u : M, (∑ v ∈ Finset.univ.erase u, w v) < w u →
    ∀ v : M, cut v = cut u ↔ v = u)

/-- Exact maximum cut on rank-1 edge weights `w(u) * w(v)` is a valid cut rule. -/
lemma maxCut_isValidCut {M : Type*} [Fintype M] [DecidableEq M]
    (w : M → ℝ) (hw : ∀ v, 0 < w v) :
    ∀ cut : M → Bool,
      (∀ alt : M → Bool,
        cutWeight (fun u v => if u = v then 0 else w u * w v) alt ≤
        cutWeight (fun u v => if u = v then 0 else w u * w v) cut) →
      IsValidCut w cut := by
  intro cut hmax
  let edge : M → M → ℝ := fun u v => if u = v then 0 else w u * w v
  constructor
  · -- Half-cut property from flipping `cut u`
    intro u
    let cut' : M → Bool := Function.update cut u (!cut u)
    have hle : cutWeight edge cut' ≤ cutWeight edge cut := hmax cut'
    have hdiff : cutWeight edge cut' - cutWeight edge cut =
        2 * w u * ((∑ v ∈ Finset.univ.erase u, if cut u = cut v then w v else 0) -
                   (∑ v ∈ Finset.univ.erase u, if cut u ≠ cut v then w v else 0)) := by
      unfold cutWeight
      rw [← Finset.sum_sub_distrib]
      have hsplit : ∀ x : M,
          (∑ y : M, if cut' x ≠ cut' y then edge x y else 0) -
          (∑ y : M, if cut x ≠ cut y then edge x y else 0) =
          ∑ y : M, ((if cut' x ≠ cut' y then edge x y else 0) -
                    (if cut x ≠ cut y then edge x y else 0)) := fun x => (Finset.sum_sub_distrib _ _).symm
      simp_rw [hsplit]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hu_term :
          ∑ y : M, ((if cut' u ≠ cut' y then edge u y else 0) - (if cut u ≠ cut y then edge u y else 0)) =
          w u * ((∑ v ∈ Finset.univ.erase u, if cut u = cut v then w v else 0) -
                 (∑ v ∈ Finset.univ.erase u, if cut u ≠ cut v then w v else 0)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        simp only [edge, ↓reduceIte, ite_self, sub_self, zero_add]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvu : v ≠ u := Finset.ne_of_mem_erase hv
        have huv : u ≠ v := hvu.symm
        simp only [cut', Function.update_self, Function.update_of_ne hvu, huv, ↓reduceIte]
        cases cut u <;> cases cut v <;> simp
      have hother :
          ∑ x ∈ Finset.univ.erase u, ∑ y : M,
            ((if cut' x ≠ cut' y then edge x y else 0) - (if cut x ≠ cut y then edge x y else 0)) =
          w u * ((∑ v ∈ Finset.univ.erase u, if cut u = cut v then w v else 0) -
                 (∑ v ∈ Finset.univ.erase u, if cut u ≠ cut v then w v else 0)) := by
        have hinner : ∀ x ∈ Finset.univ.erase u,
            ∑ y : M, ((if cut' x ≠ cut' y then edge x y else 0) - (if cut x ≠ cut y then edge x y else 0)) =
            w u * ((if cut u = cut x then w x else 0) - (if cut u ≠ cut x then w x else 0)) := by
          intro x hx
          have hxu : x ≠ u := Finset.ne_of_mem_erase hx
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          have hrest : ∑ y ∈ Finset.univ.erase u,
              ((if cut' x ≠ cut' y then edge x y else 0) - (if cut x ≠ cut y then edge x y else 0)) = 0 := by
            refine Finset.sum_eq_zero fun y hy => ?_
            have hyu : y ≠ u := Finset.ne_of_mem_erase hy
            simp [cut', Function.update_of_ne hxu, Function.update_of_ne hyu]
          rw [hrest, add_zero]
          simp only [cut', Function.update_self, Function.update_of_ne hxu, edge, hxu, ↓reduceIte]
          cases cut u <;> cases cut x <;> simp [mul_comm]
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hu_term, hother]; ring
    have hsum_all : (∑ v ∈ Finset.univ.erase u, if cut u = cut v then w v else 0) +
        (∑ v ∈ Finset.univ.erase u, if cut u ≠ cut v then w v else 0) =
        ∑ v ∈ Finset.univ.erase u, w v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by by_cases h : cut u = cut v <;> simp [h]
    have hwu := hw u
    nlinarith
  · -- Automatic singleton isolation when w u > ∑_{v ≠ u} w v
    intro u hdom v
    constructor
    · intro hcv
      by_contra hvu
      -- Moving v to the opposite side strictly increases cutWeight!
      let cut' : M → Bool := Function.update cut v (!cut v)
      have hle : cutWeight edge cut' ≤ cutWeight edge cut := hmax cut'
      have hdiff : cutWeight edge cut' - cutWeight edge cut =
          2 * w v * ((∑ z ∈ Finset.univ.erase v, if cut v = cut z then w z else 0) -
                     (∑ z ∈ Finset.univ.erase v, if cut v ≠ cut z then w z else 0)) := by
        unfold cutWeight
        rw [← Finset.sum_sub_distrib]
        have hsplit : ∀ x : M,
            (∑ y : M, if cut' x ≠ cut' y then edge x y else 0) -
            (∑ y : M, if cut x ≠ cut y then edge x y else 0) =
            ∑ y : M, ((if cut' x ≠ cut' y then edge x y else 0) -
                      (if cut x ≠ cut y then edge x y else 0)) := fun x => (Finset.sum_sub_distrib _ _).symm
        simp_rw [hsplit]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        have hv_term :
            ∑ y : M, ((if cut' v ≠ cut' y then edge v y else 0) - (if cut v ≠ cut y then edge v y else 0)) =
            w v * ((∑ z ∈ Finset.univ.erase v, if cut v = cut z then w z else 0) -
                   (∑ z ∈ Finset.univ.erase v, if cut v ≠ cut z then w z else 0)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
          simp only [edge, ↓reduceIte, ite_self, sub_self, zero_add]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          have hzv : z ≠ v := Finset.ne_of_mem_erase hz
          have hvz : v ≠ z := hzv.symm
          simp only [cut', Function.update_self, Function.update_of_ne hzv, hvz, ↓reduceIte]
          cases cut v <;> cases cut z <;> simp
        have hother :
            ∑ x ∈ Finset.univ.erase v, ∑ y : M,
              ((if cut' x ≠ cut' y then edge x y else 0) - (if cut x ≠ cut y then edge x y else 0)) =
            w v * ((∑ z ∈ Finset.univ.erase v, if cut v = cut z then w z else 0) -
                   (∑ z ∈ Finset.univ.erase v, if cut v ≠ cut z then w z else 0)) := by
          have hinner : ∀ x ∈ Finset.univ.erase v,
              ∑ y : M, ((if cut' x ≠ cut' y then edge x y else 0) - (if cut x ≠ cut y then edge x y else 0)) =
              w v * ((if cut v = cut x then w x else 0) - (if cut v ≠ cut x then w x else 0)) := by
            intro x hx
            have hxv : x ≠ v := Finset.ne_of_mem_erase hx
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
            have hrest : ∑ y ∈ Finset.univ.erase v,
                ((if cut' x ≠ cut' y then edge x y else 0) - (if cut x ≠ cut y then edge x y else 0)) = 0 := by
              refine Finset.sum_eq_zero fun y hy => ?_
              have hyv : y ≠ v := Finset.ne_of_mem_erase hy
              simp [cut', Function.update_of_ne hxv, Function.update_of_ne hyv]
            rw [hrest, add_zero]
            simp only [cut', Function.update_self, Function.update_of_ne hxv, edge, hxv, ↓reduceIte]
            cases cut v <;> cases cut x <;> simp [mul_comm]
          rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_sub_distrib]
        rw [hv_term, hother]; ring
      -- u ∈ Finset.univ.erase v and cut v = cut u, so same-side sum ≥ w u > ∑_{z ≠ u} w z ≥ opp-side sum!
      have hsame_ge : w u ≤ ∑ z ∈ Finset.univ.erase v, if cut v = cut z then w z else 0 := by
        have humem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvu, Finset.mem_univ u⟩
        calc w u = (if cut v = cut u then w u else 0) := by rw [if_pos hcv]
          _ ≤ ∑ z ∈ Finset.univ.erase v, if cut v = cut z then w z else 0 :=
              Finset.single_le_sum (f := fun z => if cut v = cut z then w z else 0)
                (fun z _ => by split_ifs <;> linarith [hw z]) humem
      have hopp_le : (∑ z ∈ Finset.univ.erase v, (if cut v ≠ cut z then w z else 0)) ≤
          ∑ z ∈ Finset.univ.erase u, w z := by
        calc (∑ z ∈ Finset.univ.erase v, (if cut v ≠ cut z then w z else 0))
            ≤ ∑ z : M, (if cut v ≠ cut z then w z else 0) :=
              Finset.sum_le_univ_sum_of_nonneg (f := fun z => if cut v ≠ cut z then w z else 0)
                fun z => by split_ifs <;> linarith [hw z]
          _ = ∑ z ∈ Finset.univ.erase u, (if cut v ≠ cut z then w z else 0) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
              simp [hcv]
          _ ≤ ∑ z ∈ Finset.univ.erase u, w z := Finset.sum_le_sum fun z _ => by
              split_ifs <;> linarith [hw z]
      nlinarith [hw v]
    · rintro rfl; rfl

/-- Sequential greedy two-bin assignment on a sorted sequence of `k` positive weights:
assigns each item `0, 1, ..., k-1` to the currently lighter bin (ties to `false`). -/
noncomputable def greedyAssign : (k : ℕ) → (Fin k → ℝ) → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, q =>
      let prev := greedyAssign k (Fin.init q)
      let W0 := ∑ i : Fin k, if prev i = false then q i.castSucc else 0
      let W1 := ∑ i : Fin k, if prev i = true then q i.castSucc else 0
      Fin.snoc prev (if W0 ≤ W1 then false else true)

/-- Core induction invariant of Proposition 1: for any nonincreasing positive sequence `q : Fin k → ℝ`,
every element in the heavier bin has weight at least the bin-weight gap `|W₀ - W₁|`. -/
lemma greedyAssign_invariant : ∀ (k : ℕ) (q : Fin k → ℝ), Antitone q → (∀ i, 0 < q i) →
    let p := greedyAssign k q
    let W0 := ∑ i : Fin k, if p i = false then q i else 0
    let W1 := ∑ i : Fin k, if p i = true then q i else 0
    (W1 ≤ W0 → ∀ i : Fin k, p i = false → W0 - W1 ≤ q i) ∧
    (W0 ≤ W1 → ∀ i : Fin k, p i = true → W1 - W0 ≤ q i) := by
  intro k
  induction k with
  | zero => intro q _ _; exact ⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    intro q hanti hpos
    set prev := greedyAssign m (Fin.init q)
    set W0 := ∑ i : Fin m, if prev i = false then q i.castSucc else 0
    set W1 := ∑ i : Fin m, if prev i = true then q i.castSucc else 0
    have hprev := ih (Fin.init q) (fun i j hij => hanti (Fin.castSucc_le_castSucc_iff.mpr hij))
      (fun i => hpos i.castSucc)
    have hlast_le : ∀ i : Fin m, q (Fin.last m) ≤ q i.castSucc :=
      fun i => hanti (Fin.le_last i.castSucc)
    have hp_def : greedyAssign (m + 1) q = Fin.snoc prev (if W0 ≤ W1 then false else true) := rfl
    have hW0_succ : ∑ i : Fin (m + 1), (if greedyAssign (m + 1) q i = false then q i else 0) =
        W0 + (if W0 ≤ W1 then q (Fin.last m) else 0) := by
      rw [Fin.sum_univ_castSucc, hp_def]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      by_cases h : W0 ≤ W1 <;> simp [h]
    have hW1_succ : ∑ i : Fin (m + 1), (if greedyAssign (m + 1) q i = true then q i else 0) =
        W1 + (if W0 ≤ W1 then 0 else q (Fin.last m)) := by
      rw [Fin.sum_univ_castSucc, hp_def]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      by_cases h : W0 ≤ W1 <;> simp [h]
    dsimp only
    rw [hW0_succ, hW1_succ]
    by_cases h01 : W0 ≤ W1
    · -- Last item placed in bin `false` (the lighter bin)
      simp only [h01, ↓reduceIte, add_zero]
      constructor
      · intro hge i hi
        revert hi
        refine Fin.lastCases ?_ (fun j => ?_) i
        · intro _; linarith
        · intro _; have hj_le := hlast_le j; linarith
      · intro hge i hi
        revert hi
        refine Fin.lastCases ?_ (fun j => ?_) i
        · intro hi; rw [hp_def, Fin.snoc_last, if_pos h01] at hi; cases hi
        · intro hi; rw [hp_def, Fin.snoc_castSucc] at hi
          have hgap : W1 - W0 ≤ q j.castSucc := hprev.2 h01 j hi
          linarith [hpos (Fin.last m)]
    · -- Last item placed in bin `true` (the lighter bin)
      have h10 : W1 ≤ W0 := le_of_not_ge h01
      simp only [h01, ↓reduceIte, add_zero]
      constructor
      · intro hge i hi
        revert hi
        refine Fin.lastCases ?_ (fun j => ?_) i
        · intro hi; rw [hp_def, Fin.snoc_last, if_neg h01] at hi; cases hi
        · intro hi; rw [hp_def, Fin.snoc_castSucc] at hi
          have hgap : W0 - W1 ≤ q j.castSucc := hprev.1 h10 j hi
          linarith [hpos (Fin.last m)]
      · intro hge i hi
        revert hi
        refine Fin.lastCases ?_ (fun j => ?_) i
        · intro _; linarith
        · intro _; have hj_le := hlast_le j; linarith

/-- Greedy descending two-bin cut on any finite type `M` with positive weights `w : M → ℝ`. -/
noncomputable def greedyCut {M : Type*} [Fintype M] (w : M → ℝ) : M → Bool :=
  let e : Fin (Fintype.card M) ≃ M := (Fintype.equivFin M).symm
  let σ := descPerm (w ∘ e)
  let assign := greedyAssign (Fintype.card M) (sortedDesc (w ∘ e))
  fun u => assign (σ.symm (e.symm u))

/-- **Proposition 1** (`prop:greedy`): Greedy descending two-bin partitioning on any finite set
with positive weights satisfies both the half-cut property `h(u) ≥ 1/2` and automatic singleton
isolation whenever `w(u) > ∑_{v ≠ u} w(v)`. -/
theorem prop_greedy {M : Type*} [Fintype M] [DecidableEq M]
    (w : M → ℝ) (hw : ∀ v, 0 < w v) :
    IsValidCut w (greedyCut w) := by
  set m := Fintype.card M
  let e : Fin m ≃ M := (Fintype.equivFin M).symm
  let σ : Equiv.Perm (Fin m) := descPerm (w ∘ e)
  let ord : Fin m ≃ M := σ.trans e
  let q : Fin m → ℝ := sortedDesc (w ∘ e)
  have hq_eq : ∀ i : Fin m, q i = w (ord i) := fun i => rfl
  have hq_anti : Antitone q := sortedDesc_antitone (w ∘ e)
  have hq_pos : ∀ i : Fin m, 0 < q i := fun i => hw (ord i)
  let assign := greedyAssign m q
  have hcut_eq : ∀ u : M, greedyCut w u = assign (ord.symm u) := fun u => rfl
  set W0 := ∑ i : Fin m, if assign i = false then q i else 0
  set W1 := ∑ i : Fin m, if assign i = true then q i else 0
  have hinv := greedyAssign_invariant m q hq_anti hq_pos
  have hsum_bin : ∀ b : Bool,
      ∑ v : M, (if greedyCut w v = b then w v else 0) =
      ∑ i : Fin m, if assign i = b then q i else 0 := by
    intro b
    rw [← Equiv.sum_comp ord]
    refine Finset.sum_congr rfl fun i _ => by simp [hcut_eq, hq_eq]
  have htot : W0 + W1 = ∑ v : M, w v := by
    simp only [W0, W1]
    rw [← hsum_bin false, ← hsum_bin true, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by cases greedyCut w v <;> simp
  constructor
  · -- Part (i): h(u) ≥ 1/2
    intro u
    have hsum_erase : ∑ v ∈ Finset.univ.erase u, w v = W0 + W1 - w u := by
      rw [htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]; ring
    have hopp_eq : ∑ v ∈ Finset.univ.erase u, (if greedyCut w u ≠ greedyCut w v then w v else 0) =
        if greedyCut w u = false then W1 else W0 := by
      simp only [W0, W1]
      rw [← hsum_bin false, ← hsum_bin true]
      cases hcu : greedyCut w u
      · simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        simp only [hcu, Bool.false_eq_true, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun v _ => by cases greedyCut w v <;> simp
      · simp only [Bool.true_eq_false, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        simp only [hcu, Bool.true_eq_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun v _ => by cases greedyCut w v <;> simp
    rw [hsum_erase, hopp_eq]
    cases hcu : greedyCut w u
    · simp only [↓reduceIte]
      have ha_u : assign (ord.symm u) = false := hcu
      rcases le_total W0 W1 with h01 | h10
      · linarith [hw u]
      · have hgap := hinv.1 h10 (ord.symm u) ha_u
        have hqu : q (ord.symm u) = w u := by simp [hq_eq]
        linarith
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have ha_u : assign (ord.symm u) = true := hcu
      rcases le_total W0 W1 with h01 | h10
      · have hgap := hinv.2 h01 (ord.symm u) ha_u
        have hqu : q (ord.symm u) = w u := by simp [hq_eq]
        linarith
      · linarith [hw u]
  · -- Part (ii): automatic singleton isolation when w u > ∑_{v ≠ u} w v
    intro u hdom v
    constructor
    · intro hcv
      by_contra hvu
      -- If v ≠ u had greedyCut w v = greedyCut w u, then u's bin has weight ≥ w u + w v,
      -- while the other bin has weight ≤ ∑_{z ≠ u} w z - w v < w u - w v,
      -- so gap > 2 * w v > w v, contradicting the invariant at v!
      have hsame_ge : w u + w v ≤ if greedyCut w u = false then W0 else W1 := by
        simp only [W0, W1]
        rw [← hsum_bin false, ← hsum_bin true]
        have hpair : w u + w v = ∑ z ∈ ({u, v} : Finset M),
            (if greedyCut w z = greedyCut w u then w z else 0) := by
          rw [Finset.sum_pair (Ne.symm hvu)]; simp [hcv]
        cases hcu : greedyCut w u
        · simp only [↓reduceIte]
          rw [hcu] at hpair
          rw [hpair]
          exact Finset.sum_le_univ_sum_of_nonneg fun z => by split_ifs <;> [exact (hw z).le; exact le_rfl]
        · simp only [Bool.true_eq_false, ↓reduceIte]
          rw [hcu] at hpair
          rw [hpair]
          exact Finset.sum_le_univ_sum_of_nonneg fun z => by split_ifs <;> [exact (hw z).le; exact le_rfl]
      have hsum_erase : W0 + W1 = w u + ∑ z ∈ Finset.univ.erase u, w z := by
        rw [htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hqv : q (ord.symm v) = w v := by simp [hq_eq]
      cases hcu : greedyCut w u
      · rw [hcu] at hsame_ge hcv; simp only [↓reduceIte] at hsame_ge
        have hW1_lt : W1 < w u - w v := by linarith
        have h10 : W1 ≤ W0 := by linarith [hw v]
        have hgap := hinv.1 h10 (ord.symm v) hcv
        linarith [hw v]
      · rw [hcu] at hsame_ge hcv; simp only [Bool.true_eq_false, ↓reduceIte] at hsame_ge
        have hW0_lt : W0 < w u - w v := by linarith
        have h01 : W0 ≤ W1 := by linarith [hw v]
        have hgap := hinv.2 h01 (ord.symm v) hcv
        linarith [hw v]
    · rintro rfl; rfl

end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
