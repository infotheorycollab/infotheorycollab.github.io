import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ZeroBgPattern

/-!
# Finite-Horizon Trapdoor Transition Probabilities vs. `K2` and `KTriple`

This module proves that the finite-horizon trapdoor transition probability
`trapdoorTransProb false x y false` on `Fin T → Bool` matches the infinite-horizon
kernels `1` (for `s = 1`), `K2` (for `s = 2`), and `KTriple` (for `s = 3`) up to
explicit `O(2^{-(T - lastOne)})` geometric tail bounds.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Basic `trapdoorTransProb` Step Unrolling and Ones Conservation -/

/-- One-step forward unrolling of `trapdoorTransProb` at time `0`. -/
lemma trapdoorTransProb_succ {T : ℕ} (s₀ : Bool) (x y : Fin (T + 1) → Bool) (sT : Bool) :
    trapdoorTransProb s₀ x y sT =
      ∑ s₁ : Bool, stepTransProb s₀ (x 0) (y 0) s₁ *
        trapdoorTransProb s₁ (Fin.tail x) (Fin.tail y) sT := by
  unfold trapdoorTransProb stepTransProb
  let e : Bool × (Fin T → Bool) ≃ (Fin (T + 1) → Bool) :=
    { toFun := fun ⟨c0, ct⟩ => Fin.cons c0 ct
      invFun := fun c => (c 0, Fin.tail c)
      left_inv := fun ⟨c0, ct⟩ => by simp
      right_inv := fun c => Fin.cons_self_tail c }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hcons_state : ∀ (c0 : Bool) (ct : Fin T → Bool) (k : Fin (T + 1)),
      stateAt s₀ x (Fin.cons c0 ct) k.succ =
        stateAt (trapdoorStep s₀ (x 0) c0).2 (Fin.tail x) ct k := by
    intro c0 ct k
    induction k using Fin.induction with
    | zero =>
      rw [stateAt_succ, stateAt_zero]
      have h0 : (0 : Fin (T + 1)).castSucc = 0 := rfl
      rw [h0, stateAt_zero]; rfl
    | succ a iha =>
      rw [stateAt_succ]
      have hcast : a.succ.castSucc = a.castSucc.succ := rfl
      rw [hcast, iha, stateAt_succ]; rfl
  have hcons_out : ∀ (c0 : Bool) (ct : Fin T → Bool),
      (trapdoorOut s₀ x (Fin.cons c0 ct) = y ∧ stateAt s₀ x (Fin.cons c0 ct) (Fin.last (T + 1)) = sT) ↔
      ((trapdoorStep s₀ (x 0) c0).1 = y 0 ∧
        trapdoorOut (trapdoorStep s₀ (x 0) c0).2 (Fin.tail x) ct = Fin.tail y ∧
        stateAt (trapdoorStep s₀ (x 0) c0).2 (Fin.tail x) ct (Fin.last T) = sT) := by
    intro c0 ct
    have hlast : (Fin.last (T + 1) : Fin (T + 2)) = (Fin.last T).succ := rfl
    rw [hlast, hcons_state]
    constructor
    · rintro ⟨hout, hst⟩
      refine ⟨?_, ?_, hst⟩
      · have h0 := congrFun hout 0
        unfold trapdoorOut at h0; simpa [stateAt_zero] using h0
      · funext i
        have hi := congrFun hout i.succ
        unfold trapdoorOut at hi ⊢
        have hcast : i.succ.castSucc = i.castSucc.succ := rfl
        rw [hcast, hcons_state] at hi
        exact hi
    · rintro ⟨h0, htail, hst⟩
      refine ⟨funext fun i => ?_, hst⟩
      refine Fin.cases ?_ ?_ i
      · unfold trapdoorOut; simpa [stateAt_zero] using h0
      · intro k; unfold trapdoorOut at htail ⊢
        have hcast : k.succ.castSucc = k.castSucc.succ := rfl
        rw [hcast, hcons_state]; exact congrFun htail k
  have hcoin : ∀ (c0 : Bool) (ct : Fin T → Bool),
      (coinDist (T + 1)).pmf (Fin.cons c0 ct) = (1 / 2 : ℝ) * (coinDist T).pmf ct := by
    intro c0 ct; rw [coinDist_pmf, coinDist_pmf, pow_succ']
  dsimp only [e, Equiv.coe_fn_mk]
  trans (∑ c0 : Bool, ∑ ct : Fin T → Bool, ∑ s₁ : Bool,
      (if trapdoorStep s₀ (x 0) c0 = (y 0, s₁) then (1 / 2 : ℝ) else 0) *
      (if trapdoorOut s₁ (Fin.tail x) ct = Fin.tail y ∧
          stateAt s₁ (Fin.tail x) ct (Fin.last T) = sT then
        (coinDist T).pmf ct else 0))
  · refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun ct _ => ?_
    rw [Finset.sum_eq_single (trapdoorStep s₀ (x 0) c0).2]
    · by_cases h1 : (trapdoorStep s₀ (x 0) c0).1 = y 0
      · have hpair : trapdoorStep s₀ (x 0) c0 = (y 0, (trapdoorStep s₀ (x 0) c0).2) :=
          Prod.ext h1 rfl
        by_cases h2 : trapdoorOut (trapdoorStep s₀ (x 0) c0).2 (Fin.tail x) ct = Fin.tail y ∧
            stateAt (trapdoorStep s₀ (x 0) c0).2 (Fin.tail x) ct (Fin.last T) = sT
        · have hl : trapdoorOut s₀ x (Fin.cons c0 ct) = y ∧
              stateAt s₀ x (Fin.cons c0 ct) (Fin.last (T + 1)) = sT :=
            (hcons_out c0 ct).mpr ⟨h1, h2.1, h2.2⟩
          rw [if_pos hl, if_pos hpair, if_pos h2, hcoin]
        · have hl : ¬ (trapdoorOut s₀ x (Fin.cons c0 ct) = y ∧
              stateAt s₀ x (Fin.cons c0 ct) (Fin.last (T + 1)) = sT) :=
            fun h => h2 ((hcons_out c0 ct).mp h).2
          simp [hl, h2]
      · have hpair : trapdoorStep s₀ (x 0) c0 ≠ (y 0, (trapdoorStep s₀ (x 0) c0).2) :=
          fun h => h1 (congrArg Prod.fst h)
        have hl : ¬ (trapdoorOut s₀ x (Fin.cons c0 ct) = y ∧
            stateAt s₀ x (Fin.cons c0 ct) (Fin.last (T + 1)) = sT) :=
          fun h => h1 ((hcons_out c0 ct).mp h).1
        simp [hl, hpair]
    · intro s₁ _ hne
      have hpair : trapdoorStep s₀ (x 0) c0 ≠ (y 0, s₁) :=
        fun h => hne (congrArg Prod.snd h).symm
      simp [hpair]
    · intro h; exact absurd (Finset.mem_univ _) h
  · conv_lhs =>
      arg 2; ext c0; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    rw [Finset.mul_sum]

lemma trapdoorTransProb_nonneg {T : ℕ} (s₀ : Bool) (x y : Fin T → Bool) (sT : Bool) :
    0 ≤ trapdoorTransProb s₀ x y sT :=
  Finset.sum_nonneg fun c _ => by split_ifs; exact (coinDist T).nonneg c; exact le_rfl

/-- Total probability over all outputs `y` and final states `sT` is `1`. -/
lemma trapdoorTransProb_sum_all {T : ℕ} (s₀ : Bool) (x : Fin T → Bool) :
    ∑ y : Fin T → Bool, ∑ sT : Bool, trapdoorTransProb s₀ x y sT = 1 := by
  unfold trapdoorTransProb
  trans (∑ c : Fin T → Bool, ∑ y : Fin T → Bool, ∑ sT : Bool,
      if trapdoorOut s₀ x c = y ∧ stateAt s₀ x c (Fin.last T) = sT then (coinDist T).pmf c else 0)
  · conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  · trans (∑ c : Fin T → Bool, (coinDist T).pmf c)
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (trapdoorOut s₀ x c)]
      · rw [Finset.sum_eq_single (stateAt s₀ x c (Fin.last T))]
        · simp
        · intro sT _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hne; apply Finset.sum_eq_zero; intro sT _; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact (coinDist T).sum_one

/-- `trapdoorTransProb s₀ x y sT = 0` unless `boolNat s₀ + countOnes x = boolNat sT + countOnes y`. -/
lemma trapdoorTransProb_eq_zero_of_ones_ne {T : ℕ} (s₀ : Bool) (x y : Fin T → Bool) (sT : Bool)
    (hne : boolNat s₀ + countOnes x ≠ boolNat sT + countOnes y) :
    trapdoorTransProb s₀ x y sT = 0 := by
  unfold trapdoorTransProb
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact hne (trapdoor_ones_conservation s₀ x c)

/-- On all-zero input `0^T` starting from `s₀ = false`, output is `0^T` and final state is `false` w.p. 1. -/
lemma trapdoorTransProb_allZero {T : ℕ} (y : Fin T → Bool) (sT : Bool) :
    trapdoorTransProb false (fun _ => false) y sT =
      if y = (fun _ => false) ∧ sT = false then 1 else 0 := by
  unfold trapdoorTransProb
  have hout : ∀ c : Fin T → Bool, trapdoorOut false (fun _ => false) c = (fun _ => false) ∧
      stateAt false (fun _ => false) c (Fin.last T) = false := by
    intro c
    have hst : ∀ k : Fin (T + 1), stateAt false (fun _ => false) c k = false := by
      intro k; induction k using Fin.induction with
      | zero => rfl
      | succ a iha => rw [stateAt_succ, iha]; cases c a <;> rfl
    refine ⟨funext fun t => ?_, hst (Fin.last T)⟩
    unfold trapdoorOut; rw [hst t.castSucc]; cases c t <;> rfl
  by_cases h : y = (fun _ => false) ∧ sT = false
  · rw [if_pos h]
    trans (∑ c : Fin T → Bool, (coinDist T).pmf c)
    · refine Finset.sum_congr rfl fun c _ => by simp [(hout c).1, (hout c).2, h.1, h.2]
    · exact (coinDist T).sum_one
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    rintro ⟨hy, hs⟩
    exact h ⟨((hout c).1.symm.trans hy).symm, ((hout c).2.symm.trans hs).symm⟩

/-- On all-zero input `0^T` starting from `s₀ = true`, probability of NOT exiting (`sT = true`) is `(1/2)^T`. -/
lemma trapdoorTransProb_allZero_held {T : ℕ} :
    ∑ y : Fin T → Bool, trapdoorTransProb true (fun _ => false) y true = (1 / 2 : ℝ) ^ T := by
  unfold trapdoorTransProb
  rw [Finset.sum_comm]
  trans (∑ c : Fin T → Bool, if stateAt true (fun _ => false) c (Fin.last T) = true then (coinDist T).pmf c else 0)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (trapdoorOut true (fun _ => false) c)]
    · by_cases h : stateAt true (fun _ => false) c (Fin.last T) = true <;> simp [h]
    · intro y _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hiff : ∀ c : Fin T → Bool,
        stateAt true (fun _ => false) c (Fin.last T) = true ↔ c = (fun _ => true) := by
      intro c; constructor
      · intro h; funext t
        by_contra hct
        have hcf : c t = false := by cases h1 : c t <;> simp_all
        have hst_false : ∀ k : ℕ, t.1 + 1 ≤ k → (hk : k ≤ T) →
            stateAt true (fun _ => false) c ⟨k, by omega⟩ = false := by
          intro k; induction k with
          | zero => intro h1 _; omega
          | succ k ihk =>
            intro h1 h2
            have hk_lt : k < T := by omega
            have hsucc : (⟨k + 1, by omega⟩ : Fin (T + 1)) = (⟨k, hk_lt⟩ : Fin T).succ := rfl
            rw [hsucc, stateAt_succ]
            by_cases hkt : k = t.1
            · have hfin : (⟨k, hk_lt⟩ : Fin T) = t := Fin.ext hkt
              rw [hfin, hcf]; simp [trapdoorStep]
            · have hcast : (⟨k, hk_lt⟩ : Fin T).castSucc = ⟨k, by omega⟩ := rfl
              rw [hcast, ihk (by omega) (by omega)]; cases c _ <;> rfl
        have hlast := hst_false T (by omega) le_rfl
        have : (⟨T, by omega⟩ : Fin (T + 1)) = Fin.last T := rfl
        rw [this, h] at hlast; exact Bool.noConfusion hlast
      · rintro rfl
        have hst : ∀ k : Fin (T + 1), stateAt true (fun _ => false) (fun _ => true) k = true := by
          intro k; induction k using Fin.induction with
          | zero => rfl
          | succ a iha => rw [stateAt_succ, iha]; rfl
        exact hst (Fin.last T)
    rw [Finset.sum_eq_single (fun _ : Fin T => true)]
    · rw [if_pos ((hiff _).mpr rfl), coinDist_pmf]
    · intro c _ hne; rw [if_neg (fun h => hne ((hiff c).mp h))]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 2. Pattern Vectors and Exact `stepTransProb` Values -/

def oneVec {T : ℕ} (p : Fin T) : Fin T → Bool := fun i => decide (i = p)
def pairVec {T : ℕ} (p₁ p₂ : Fin T) : Fin T → Bool := fun i => decide (i = p₁ ∨ i = p₂)
def tripleVec {T : ℕ} (p₁ p₂ p₃ : Fin T) : Fin T → Bool :=
  fun i => decide (i = p₁ ∨ i = p₂ ∨ i = p₃)

lemma oneVec_zero_self {T : ℕ} : oneVec (0 : Fin (T + 1)) 0 = true := by simp [oneVec]
lemma oneVec_succ_zero {T : ℕ} (p : Fin T) : oneVec p.succ 0 = false := by
  simp [oneVec, (Fin.succ_ne_zero p).symm]
lemma oneVec_tail_zero {T : ℕ} : Fin.tail (oneVec (0 : Fin (T + 1))) = fun _ => false := by
  funext i; simp [Fin.tail, oneVec, Fin.succ_ne_zero]
lemma oneVec_tail_succ {T : ℕ} (p : Fin T) : Fin.tail (oneVec p.succ) = oneVec p := by
  funext i; simp [Fin.tail, oneVec]

lemma pairVec_zero_succ_zero {T : ℕ} (p : Fin T) : pairVec (0 : Fin (T + 1)) p.succ 0 = true := by
  simp [pairVec]
lemma pairVec_succ_succ_zero {T : ℕ} (p₁ p₂ : Fin T) : pairVec p₁.succ p₂.succ 0 = false := by
  simp [pairVec, (Fin.succ_ne_zero p₁).symm, (Fin.succ_ne_zero p₂).symm]
lemma pairVec_tail_zero_succ {T : ℕ} (p : Fin T) :
    Fin.tail (pairVec (0 : Fin (T + 1)) p.succ) = oneVec p := by
  funext i; simp [Fin.tail, pairVec, oneVec, Fin.succ_ne_zero]
lemma pairVec_tail_succ_succ {T : ℕ} (p₁ p₂ : Fin T) :
    Fin.tail (pairVec p₁.succ p₂.succ) = pairVec p₁ p₂ := by
  funext i; simp [Fin.tail, pairVec]

lemma tripleVec_zero_succ_succ_zero {T : ℕ} (p₂ p₃ : Fin T) :
    tripleVec (0 : Fin (T + 1)) p₂.succ p₃.succ 0 = true := by simp [tripleVec]
lemma tripleVec_succ_succ_succ_zero {T : ℕ} (p₁ p₂ p₃ : Fin T) :
    tripleVec p₁.succ p₂.succ p₃.succ 0 = false := by
  simp [tripleVec, (Fin.succ_ne_zero p₁).symm, (Fin.succ_ne_zero p₂).symm, (Fin.succ_ne_zero p₃).symm]
lemma tripleVec_tail_zero_succ_succ {T : ℕ} (p₂ p₃ : Fin T) :
    Fin.tail (tripleVec (0 : Fin (T + 1)) p₂.succ p₃.succ) = pairVec p₂ p₃ := by
  funext i; simp [Fin.tail, tripleVec, pairVec, Fin.succ_ne_zero]
lemma tripleVec_tail_succ_succ_succ {T : ℕ} (p₁ p₂ p₃ : Fin T) :
    Fin.tail (tripleVec p₁.succ p₂.succ p₃.succ) = tripleVec p₁ p₂ p₃ := by
  funext i; simp [Fin.tail, tripleVec]

lemma stepTransProb_table :
    stepTransProb false false false false = 1 ∧
    stepTransProb false false false true = 0 ∧
    stepTransProb false false true false = 0 ∧
    stepTransProb false false true true = 0 ∧
    stepTransProb false true false false = 0 ∧
    stepTransProb false true false true = 1 / 2 ∧
    stepTransProb false true true false = 1 / 2 ∧
    stepTransProb false true true true = 0 ∧
    stepTransProb true false false false = 0 ∧
    stepTransProb true false false true = 1 / 2 ∧
    stepTransProb true false true false = 1 / 2 ∧
    stepTransProb true false true true = 0 ∧
    stepTransProb true true false false = 0 ∧
    stepTransProb true true false true = 0 ∧
    stepTransProb true true true false = 0 ∧
    stepTransProb true true true true = 1 := by
  unfold stepTransProb
  repeat' constructor
  all_goals (rw [Fintype.sum_bool]; simp [trapdoorStep]; try norm_num)

lemma stepTransProb_swap (s x y s' : Bool) :
    stepTransProb s x y s' = stepTransProb x s y s' := by
  unfold stepTransProb; rw [Fintype.sum_bool, Fintype.sum_bool]
  cases s <;> cases x <;> cases y <;> cases s' <;> simp [trapdoorStep]

lemma trapdoorTransProb_swap_head {T : ℕ} (x y : Fin (T + 1) → Bool) (sT : Bool)
    (hx0 : x 0 = false) :
    trapdoorTransProb true x y sT =
      trapdoorTransProb false (Function.update x 0 true) y sT := by
  rw [trapdoorTransProb_succ, trapdoorTransProb_succ]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  have htail : Fin.tail (Function.update x 0 true) = Fin.tail x := by
    funext i; simp [Fin.tail, Function.update]
  rw [hx0, Function.update_self, stepTransProb_swap, htail]

lemma update_oneVec_succ {T : ℕ} (p : Fin T) :
    Function.update (oneVec p.succ) 0 true = pairVec 0 p.succ := by
  funext i; refine Fin.cases ?_ ?_ i
  · simp [Function.update, pairVec]
  · intro k; simp [Function.update, oneVec, pairVec, Fin.succ_ne_zero]

lemma update_pairVec_succ_succ {T : ℕ} (p₁ p₂ : Fin T) :
    Function.update (pairVec p₁.succ p₂.succ) 0 true = tripleVec 0 p₁.succ p₂.succ := by
  funext i; refine Fin.cases ?_ ?_ i
  · simp [Function.update, tripleVec]
  · intro k; simp [Function.update, pairVec, tripleVec, Fin.succ_ne_zero]

/-! ### 3. Singleton (`s = 1`) and Geometric Tail Approximation -/

lemma trapdoorTransProb_held_singleton {T : ℕ} (q : Fin T) :
    trapdoorTransProb true (fun _ => false) (oneVec q) false = (1 / 2 : ℝ) ^ (q.1 + 1) := by
  induction T with
  | zero => exact q.elim0
  | succ T ih =>
    rw [trapdoorTransProb_succ, Fintype.sum_bool]
    have htab := stepTransProb_table
    refine Fin.cases ?_ ?_ q
    · have htail_x : Fin.tail (fun _ : Fin (T + 1) => false) = fun _ => false := rfl
      rw [oneVec_zero_self, oneVec_tail_zero, htail_x, htab.2.2.2.2.2.2.2.2.2.2.2.1,
        htab.2.2.2.2.2.2.2.2.2.2.1, trapdoorTransProb_allZero]
      simp
    · intro q'
      have htail_x : Fin.tail (fun _ : Fin (T + 1) => false) = fun _ => false := rfl
      rw [oneVec_succ_zero, oneVec_tail_succ, htail_x, htab.2.2.2.2.2.2.2.2.2.1,
        htab.2.2.2.2.2.2.2.2.1, ih q']
      simp [pow_succ']

lemma trapdoorTransProb_singleton {T : ℕ} (p q : Fin T) :
    trapdoorTransProb false (oneVec p) (oneVec q) false =
      if p.1 ≤ q.1 then (1 / 2 : ℝ) ^ (q.1 - p.1 + 1) else 0 := by
  induction T with
  | zero => exact p.elim0
  | succ T ih =>
    rw [trapdoorTransProb_succ, Fintype.sum_bool]
    have htab := stepTransProb_table
    refine Fin.cases ?_ ?_ p
    · refine Fin.cases ?_ ?_ q
      · rw [oneVec_zero_self, oneVec_tail_zero, htab.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.1,
          trapdoorTransProb_allZero]
        simp
      · intro q'
        rw [oneVec_zero_self, oneVec_succ_zero, oneVec_tail_zero, oneVec_tail_succ,
          htab.2.2.2.2.2.1, htab.2.2.2.2.1, trapdoorTransProb_held_singleton q']
        simp [pow_succ']
    · intro p'
      refine Fin.cases ?_ ?_ q
      · rw [oneVec_succ_zero, oneVec_zero_self, htab.2.2.2.1, htab.2.2.1]; simp
      · intro q'
        rw [oneVec_succ_zero, oneVec_succ_zero, oneVec_tail_succ, oneVec_tail_succ,
          htab.2.1, htab.1, ih p' q']
        simp

lemma geom_trunc_approx (a K : ℕ) (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ k, |f k| ≤ M) :
    |(∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) * f (a + j)) -
      (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * f (a + j))| ≤ M * (1 / 2 : ℝ) ^ K := by
  let g : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ (j + 1) * f (a + j)
  have hgeom : Summable (fun j : ℕ => ((1 / 2 : ℝ) * M) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum : Summable g := by
    refine Summable.of_norm_bounded hgeom fun j => ?_
    rw [Real.norm_eq_abs]
    dsimp only [g]
    rw [abs_mul, abs_of_nonneg (by positivity), pow_succ']
    calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j * |f (a + j)|
        ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j * M := mul_le_mul_of_nonneg_left (hf (a + j)) (by positivity)
      _ = (1 / 2 : ℝ) * M * (1 / 2 : ℝ) ^ j := by ring
  have hsplit : (∑ j ∈ Finset.range K, g j) + (∑' j : ℕ, g (j + K)) = ∑' j : ℕ, g j :=
    hsum.sum_add_tsum_nat_add K
  have hsub : (∑ j ∈ Finset.range K, g j) - ∑' j : ℕ, g j = -(∑' j : ℕ, g (j + K)) := by
    rw [← hsplit]; ring
  change |(∑ j ∈ Finset.range K, g j) - ∑' j : ℕ, g j| ≤ M * (1 / 2 : ℝ) ^ K
  rw [hsub, abs_neg]
  have hsum_tail : Summable (fun j : ℕ => g (j + K)) :=
    hsum.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hsum_dom : Summable (fun j : ℕ => ((1 / 2 : ℝ) * M * (1 / 2 : ℝ) ^ K) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h1 : |∑' j : ℕ, g (j + K)| ≤ ∑' j : ℕ, |g (j + K)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_tail.norm
  have h2 : (∑' j : ℕ, |g (j + K)|) ≤ ∑' j : ℕ, ((1 / 2 : ℝ) * M * (1 / 2 : ℝ) ^ K) * (1 / 2 : ℝ) ^ j := by
    refine hsum_tail.abs.tsum_le_tsum (fun j => ?_) hsum_dom
    dsimp only [g]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ (j + K + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ j := by
      rw [pow_succ', pow_add]; ring
    rw [hpow]
    calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ j * |f (a + (j + K))|
        ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ j * M :=
          mul_le_mul_of_nonneg_left (hf (a + (j + K))) (by positivity)
      _ = (1 / 2 : ℝ) * M * (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ j := by ring
  have h3 : (∑' j : ℕ, ((1 / 2 : ℝ) * M * (1 / 2 : ℝ) ^ K) * (1 / 2 : ℝ) ^ j) = M * (1 / 2 : ℝ) ^ K := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  linarith

/-- Finite-horizon shifted singleton expectation approximates `A2 f (p.1 + 1)` within `M * (1/2)^(T - p.1)`. -/
lemma trapdoorTransProb_A2_shift_approx {T : ℕ} (p : Fin T) (f : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ k, |f k| ≤ M) :
    |(∑ q : Fin T, trapdoorTransProb false (oneVec p) (oneVec q) false * f (q.1 + 1)) -
      A2 f (p.1 + 1)| ≤ M * (1 / 2 : ℝ) ^ (T - p.1) := by
  have hsum_eq : (∑ q : Fin T, trapdoorTransProb false (oneVec p) (oneVec q) false * f (q.1 + 1)) =
      ∑ j ∈ Finset.range (T - p.1), (1 / 2 : ℝ) ^ (j + 1) * f (p.1 + 1 + j) := by
    simp_rw [trapdoorTransProb_singleton]
    have hsplit : (∑ q : Fin T, (if p.1 ≤ q.1 then (1 / 2 : ℝ) ^ (q.1 - p.1 + 1) else 0) * f (q.1 + 1)) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin T => p.1 ≤ q.1), (1 / 2 : ℝ) ^ (q.1 - p.1 + 1) * f (q.1 + 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [hsplit]
    refine Finset.sum_nbij (fun q => q.1 - p.1) ?_ ?_ ?_ ?_
    · intro q hq; exact Finset.mem_range.mpr (by have := q.2; have := (Finset.mem_filter.mp hq).2; omega)
    · intro q1 hq1 q2 hq2 h
      have h1 := (Finset.mem_filter.mp hq1).2; have h2 := (Finset.mem_filter.mp hq2).2
      dsimp only at h
      exact Fin.ext (by omega)
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨⟨p.1 + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
    · intro q hq
      have h1 := (Finset.mem_filter.mp hq).2
      have harg : p.1 + 1 + (q.1 - p.1) = q.1 + 1 := by omega
      rw [harg]
  rw [hsum_eq]
  unfold A2
  rw [if_neg (Nat.succ_ne_zero _)]
  exact geom_trunc_approx (p.1 + 1) (T - p.1) f M hM hf

/-- Same for `gTriple f a (p.1 + 1)` when `1 ≤ a`. -/
lemma trapdoorTransProb_gTriple_shift_approx {T : ℕ} (a : ℕ) (ha : 1 ≤ a) (p : Fin T)
    (f : ℕ → ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ i j, |f i j| ≤ M) :
    |(∑ q : Fin T, trapdoorTransProb false (oneVec p) (oneVec q) false * f a (q.1 + 1)) -
      gTriple f a (p.1 + 1)| ≤ M * (1 / 2 : ℝ) ^ (T - p.1) := by
  have h := trapdoorTransProb_A2_shift_approx p (f a) M hM (fun k => hf a k)
  have hEq : gTriple f a (p.1 + 1) = A2 (f a) (p.1 + 1) := by
    unfold gTriple A2
    have h1 : ¬ (a = 0 ∨ p.1 + 1 = 0) := by omega
    rw [if_neg h1, if_neg (Nat.succ_ne_zero _)]
  rwa [hEq]

/-! ### 4. Pair (`s = 2`) Finite-Horizon Approximation for `K2` -/

/-- Pair output expectation on finite horizon `T`:
For any `f : ℕ → ℝ` with `|f k| ≤ M`, starting from `s₀ = false` with input ones at `p₁ < p₂ < T`
(`d = p₂ - p₁`), the finite-horizon expectation of `f (q₂ - q₁)` over outputs exiting by `T`
approximates `K2 f d` within `2 * M * (1/2)^(T - p₂)`. -/
lemma trapdoorTransProb_pair_expect_approx {T : ℕ} (p₁ p₂ : Fin T) (hp : p₁.1 < p₂.1)
    (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ k, |f k| ≤ M) :
    |(∑ q₁ : Fin T, ∑ q₂ : Fin T,
        if q₁.1 < q₂.1 then
          trapdoorTransProb false (pairVec p₁ p₂) (pairVec q₁ q₂) false * f (q₂.1 - q₁.1)
        else 0) - K2 f (p₂.1 - p₁.1)| ≤ 2 * M * (1 / 2 : ℝ) ^ (T - p₂.1) := by
  induction T with
  | zero => exact p₁.elim0
  | succ T ih =>
    have htab := stepTransProb_table
    have hsum_split : ∀ (x : Fin (T + 1) → Bool),
        (∑ q₁ : Fin (T + 1), ∑ q₂ : Fin (T + 1),
          if q₁.1 < q₂.1 then trapdoorTransProb false x (pairVec q₁ q₂) false * f (q₂.1 - q₁.1) else 0) =
        (∑ q₂' : Fin T, trapdoorTransProb false x (pairVec 0 q₂'.succ) false * f (q₂'.1 + 1)) +
        (∑ q₁' : Fin T, ∑ q₂' : Fin T,
          if q₁'.1 < q₂'.1 then trapdoorTransProb false x (pairVec q₁'.succ q₂'.succ) false * f (q₂'.1 - q₁'.1) else 0) := by
      intro x
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_pos, Nat.sub_zero]
      · refine Finset.sum_congr rfl fun q₁' _ => ?_
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, zero_add,
          Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    rw [hsum_split]
    revert hp
    refine Fin.cases ?_ ?_ p₁
    · refine Fin.cases (fun h => absurd h (Nat.lt_irrefl 0)) ?_ p₂
      intro p₂' _
      have hT1 : (∑ q₂' : Fin T,
            trapdoorTransProb false (pairVec 0 p₂'.succ) (pairVec 0 q₂'.succ) false * f (q₂'.1 + 1)) =
          (1 / 2 : ℝ) * ∑ q₂' : Fin T,
            trapdoorTransProb false (oneVec p₂') (oneVec q₂') false * f (q₂'.1 + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        rw [trapdoorTransProb_succ, Fintype.sum_bool, pairVec_zero_succ_zero, pairVec_zero_succ_zero,
          pairVec_tail_zero_succ, pairVec_tail_zero_succ, htab.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.1]
        ring
      have hA2_err := trapdoorTransProb_A2_shift_approx p₂' f M hM hf
      have hT2 : (∑ q₁' : Fin T, ∑ q₂' : Fin T,
            if q₁'.1 < q₂'.1 then
              trapdoorTransProb false (pairVec 0 p₂'.succ) (pairVec q₁'.succ q₂'.succ) false * f (q₂'.1 - q₁'.1)
            else 0) =
          (1 / 2 : ℝ) * ∑ q₁' : Fin T, ∑ q₂' : Fin T,
            if q₁'.1 < q₂'.1 then
              trapdoorTransProb true (oneVec p₂') (pairVec q₁' q₂') false * f (q₂'.1 - q₁'.1)
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        by_cases hlt : q₁'.1 < q₂'.1
        · rw [if_pos hlt, if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool,
            pairVec_zero_succ_zero, pairVec_succ_succ_zero, pairVec_tail_zero_succ,
            pairVec_tail_succ_succ, htab.2.2.2.2.2.1, htab.2.2.2.2.1]
          ring
        · simp [hlt]
      cases T with
      | zero => exact p₂'.elim0
      | succ T' =>
        revert hT1 hA2_err hT2
        refine Fin.cases ?_ ?_ p₂'
        · intro hT1 hA2_err hT2
          have hT2_eq : (∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1),
                if q₁'.1 < q₂'.1 then
                  trapdoorTransProb true (oneVec 0) (pairVec q₁' q₂') false * f (q₂'.1 - q₁'.1)
                else 0) =
              ∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (q₂''.1 + 1) := by
            rw [Fin.sum_univ_succ]
            have hrest0 : (∑ q₁'' : Fin T', ∑ q₂' : Fin (T' + 1),
                if q₁''.succ.1 < q₂'.1 then
                  trapdoorTransProb true (oneVec 0) (pairVec q₁''.succ q₂') false * f (q₂'.1 - q₁''.succ.1)
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun q₁'' _ => Finset.sum_eq_zero fun q₂' _ => ?_
              by_cases hlt : q₁''.succ.1 < q₂'.1
              · rw [if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool, oneVec_zero_self]
                have hy0 : pairVec q₁''.succ q₂' 0 = false := by
                  simp only [pairVec, decide_eq_false_iff_not, not_or]
                  exact ⟨(Fin.succ_ne_zero _).symm, fun h => by subst h; simp at hlt⟩
                rw [hy0, htab.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.2.2.2.2.1]
                ring
              · rw [if_neg hlt]
            rw [hrest0, add_zero, Fin.sum_univ_succ]
            simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_pos, Nat.sub_zero]
            refine Finset.sum_congr rfl fun q₂'' _ => ?_
            rw [trapdoorTransProb_succ, Fintype.sum_bool, oneVec_zero_self, pairVec_zero_succ_zero,
              oneVec_tail_zero, pairVec_tail_zero_succ, htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
              htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, trapdoorTransProb_held_singleton]
            ring
          have hT2_err : |(∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (q₂''.1 + 1)) - A2 f 1| ≤
              M * (1 / 2 : ℝ) ^ T' := by
            have hsum_r : (∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (q₂''.1 + 1)) =
                ∑ j ∈ Finset.range T', (1 / 2 : ℝ) ^ (j + 1) * f (1 + j) := by
              refine Finset.sum_nbij (fun q => q.1) (fun q _ => Finset.mem_range.mpr q.2)
                (fun _ _ _ _ h => Fin.ext h) (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
                (fun q _ => by rw [add_comm])
            rw [hsum_r]; unfold A2; rw [if_neg (by norm_num)]
            exact geom_trunc_approx 1 T' f M hM hf
          have hK2_1 : K2 f ((0 : Fin (T' + 1)).succ.1 - (0 : Fin (T' + 2)).1) = A2 f 1 := by simp [K2, T2]
          rw [hT1, hT2, hT2_eq, hK2_1]
          have hsub_t : T' + 1 + 1 - (0 : Fin (T' + 1)).succ.1 = T' + 1 := by simp
          rw [hsub_t]
          have hrew : (1 / 2 : ℝ) * (∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec 0) (oneVec q₂') false * f (q₂'.1 + 1)) +
              (1 / 2 : ℝ) * (∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (q₂''.1 + 1)) - A2 f 1 =
              (1 / 2 : ℝ) * ((∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec 0) (oneVec q₂') false * f (q₂'.1 + 1)) - A2 f 1) +
              (1 / 2 : ℝ) * ((∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (q₂''.1 + 1)) - A2 f 1) := by ring
          rw [hrew]
          have htri := abs_add_le
            ((1 / 2 : ℝ) * ((∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec 0) (oneVec q₂') false * f (q₂'.1 + 1)) - A2 f 1))
            ((1 / 2 : ℝ) * ((∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (q₂''.1 + 1)) - A2 f 1))
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
          simp only [Fin.val_zero, zero_add, Nat.sub_zero] at hA2_err
          have hpowM : M * (1 / 2 : ℝ) ^ (T' + 1) = (1 / 2 : ℝ) * (M * (1 / 2 : ℝ) ^ T') := by
            rw [pow_succ']; ring
          have hnn : 0 ≤ M * (1 / 2 : ℝ) ^ (T' + 1) := by positivity
          linarith
        · intro p₂'' hT1 hA2_err hT2
          have hswap : ∀ y : Fin (T' + 1) → Bool,
              trapdoorTransProb true (oneVec p₂''.succ) y false =
              trapdoorTransProb false (pairVec 0 p₂''.succ) y false := by
            intro y
            rw [trapdoorTransProb_swap_head (oneVec p₂''.succ) y false (oneVec_succ_zero p₂''),
              update_oneVec_succ]
          have hih := ih (0 : Fin (T' + 1)) p₂''.succ (by simp)
          have hK2_rec : K2 f (p₂''.succ.succ.1 - (0 : Fin (T' + 2)).1) =
              (1 / 2 : ℝ) * A2 f (p₂''.succ.1 + 1) + (1 / 2 : ℝ) * K2 f (p₂''.succ.1 - (0 : Fin (T' + 1)).1) := by
            have h1 : p₂''.succ.succ.1 - (0 : Fin (T' + 2)).1 = (p₂''.1 + 1) + 1 := by simp
            have h2 : p₂''.succ.1 - (0 : Fin (T' + 1)).1 = p₂''.1 + 1 := by simp
            have h3 : p₂''.succ.1 + 1 = (p₂''.1 + 1) + 1 := by simp
            rw [h1, h2, h3]; unfold K2; simp only [T2]; ring
          rw [hT1, hT2, hK2_rec]
          simp_rw [hswap]
          have hsub_eq : T' + 1 + 1 - p₂''.succ.succ.1 = T' + 1 - p₂''.succ.1 := by simp
          rw [hsub_eq]
          have hrew : (1 / 2 : ℝ) * (∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec p₂''.succ) (oneVec q₂') false * f (q₂'.1 + 1)) +
              (1 / 2 : ℝ) * (∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1), if q₁'.1 < q₂'.1 then
                trapdoorTransProb false (pairVec 0 p₂''.succ) (pairVec q₁' q₂') false * f (q₂'.1 - q₁'.1) else 0) -
              ((1 / 2 : ℝ) * A2 f (p₂''.succ.1 + 1) + (1 / 2 : ℝ) * K2 f (p₂''.succ.1 - (0 : Fin (T' + 1)).1)) =
              (1 / 2 : ℝ) * ((∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec p₂''.succ) (oneVec q₂') false * f (q₂'.1 + 1)) - A2 f (p₂''.succ.1 + 1)) +
              (1 / 2 : ℝ) * ((∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1), if q₁'.1 < q₂'.1 then
                trapdoorTransProb false (pairVec 0 p₂''.succ) (pairVec q₁' q₂') false * f (q₂'.1 - q₁'.1) else 0) -
                K2 f (p₂''.succ.1 - (0 : Fin (T' + 1)).1)) := by ring
          rw [hrew]
          have htri := abs_add_le
            ((1 / 2 : ℝ) * ((∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec p₂''.succ) (oneVec q₂') false * f (q₂'.1 + 1)) - A2 f (p₂''.succ.1 + 1)))
            ((1 / 2 : ℝ) * ((∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1), if q₁'.1 < q₂'.1 then
              trapdoorTransProb false (pairVec 0 p₂''.succ) (pairVec q₁' q₂') false * f (q₂'.1 - q₁'.1) else 0) -
              K2 f (p₂''.succ.1 - (0 : Fin (T' + 1)).1)))
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
          have hnn : 0 ≤ M * (1 / 2 : ℝ) ^ (T' + 1 - p₂''.succ.1) := by positivity
          linarith
    · intro p₁'
      refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) ?_ p₂
      intro p₂' hp'
      have hp'' : p₁'.1 < p₂'.1 := by simp only [Fin.val_succ, Nat.add_lt_add_iff_right] at hp'; exact hp'
      have hT1_0 : (∑ q₂' : Fin T,
          trapdoorTransProb false (pairVec p₁'.succ p₂'.succ) (pairVec 0 q₂'.succ) false * f (q₂'.1 + 1)) = 0 := by
        refine Finset.sum_eq_zero fun q₂' _ => ?_
        rw [trapdoorTransProb_succ, Fintype.sum_bool, pairVec_succ_succ_zero, pairVec_zero_succ_zero,
          htab.2.2.2.1, htab.2.2.1]; ring
      have hT2_eq : (∑ q₁' : Fin T, ∑ q₂' : Fin T,
          if q₁'.1 < q₂'.1 then
            trapdoorTransProb false (pairVec p₁'.succ p₂'.succ) (pairVec q₁'.succ q₂'.succ) false * f (q₂'.1 - q₁'.1)
          else 0) =
          ∑ q₁' : Fin T, ∑ q₂' : Fin T,
            if q₁'.1 < q₂'.1 then
              trapdoorTransProb false (pairVec p₁' p₂') (pairVec q₁' q₂') false * f (q₂'.1 - q₁'.1)
            else 0 := by
        refine Finset.sum_congr rfl fun q₁' _ => Finset.sum_congr rfl fun q₂' _ => ?_
        by_cases hlt : q₁'.1 < q₂'.1
        · rw [if_pos hlt, if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool,
            pairVec_succ_succ_zero, pairVec_succ_succ_zero, pairVec_tail_succ_succ,
            pairVec_tail_succ_succ, htab.2.1, htab.1]; ring
        · simp [hlt]
      rw [hT1_0, zero_add, hT2_eq]
      have hsub1 : p₂'.succ.1 - p₁'.succ.1 = p₂'.1 - p₁'.1 := by simp
      have hsub2 : T + 1 - p₂'.succ.1 = T - p₂'.1 := by simp
      rw [hsub1, hsub2]
      exact ih p₁' p₂' hp''

/-! ### 5. Triple (`s = 3`) Finite-Horizon Approximations for `uTriple` and `KTriple` -/

/-- Finite-horizon approximation for `uTriple`:
For `off ≥ 1`, `p₁ < p₂ < T`, and bounded `f : ℕ → ℕ → ℝ` (`|f i j| ≤ M`),
the expectation of `f (off + q₁) (q₂ - q₁)` over pair outputs approximates
`uTriple f (off + p₁) (p₂ - p₁)` within `2 * M * (1/2)^(T - p₂)`. -/
lemma trapdoorTransProb_uTriple_approx {T : ℕ} (off : ℕ) (hoff : 1 ≤ off)
    (p₁ p₂ : Fin T) (hp : p₁.1 < p₂.1)
    (f : ℕ → ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ i j, |f i j| ≤ M) :
    |(∑ q₁ : Fin T, ∑ q₂ : Fin T,
        if q₁.1 < q₂.1 then
          trapdoorTransProb false (pairVec p₁ p₂) (pairVec q₁ q₂) false * f (off + q₁.1) (q₂.1 - q₁.1)
        else 0) - uTriple f (off + p₁.1) (p₂.1 - p₁.1)| ≤ 2 * M * (1 / 2 : ℝ) ^ (T - p₂.1) := by
  induction T generalizing off with
  | zero => exact p₁.elim0
  | succ T ih =>
    have htab := stepTransProb_table
    have hsum_split : ∀ (x : Fin (T + 1) → Bool),
        (∑ q₁ : Fin (T + 1), ∑ q₂ : Fin (T + 1),
          if q₁.1 < q₂.1 then trapdoorTransProb false x (pairVec q₁ q₂) false * f (off + q₁.1) (q₂.1 - q₁.1) else 0) =
        (∑ q₂' : Fin T, trapdoorTransProb false x (pairVec 0 q₂'.succ) false * f off (q₂'.1 + 1)) +
        (∑ q₁' : Fin T, ∑ q₂' : Fin T,
          if q₁'.1 < q₂'.1 then trapdoorTransProb false x (pairVec q₁'.succ q₂'.succ) false * f (off + 1 + q₁'.1) (q₂'.1 - q₁'.1) else 0) := by
      intro x
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_pos,
          Nat.sub_zero, add_zero]
      · refine Finset.sum_congr rfl fun q₁' _ => ?_
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, zero_add,
          Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        by_cases hlt : q₁'.1 < q₂'.1
        · rw [if_pos hlt, if_pos hlt]; congr 2; omega
        · simp [hlt]
    rw [hsum_split]
    revert hp
    refine Fin.cases ?_ ?_ p₁
    · refine Fin.cases (fun h => absurd h (Nat.lt_irrefl 0)) ?_ p₂
      intro p₂' _
      have hT1 : (∑ q₂' : Fin T,
            trapdoorTransProb false (pairVec 0 p₂'.succ) (pairVec 0 q₂'.succ) false * f off (q₂'.1 + 1)) =
          (1 / 2 : ℝ) * ∑ q₂' : Fin T,
            trapdoorTransProb false (oneVec p₂') (oneVec q₂') false * f off (q₂'.1 + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        rw [trapdoorTransProb_succ, Fintype.sum_bool, pairVec_zero_succ_zero, pairVec_zero_succ_zero,
          pairVec_tail_zero_succ, pairVec_tail_zero_succ, htab.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.1]
        ring
      have hg_err := trapdoorTransProb_gTriple_shift_approx off hoff p₂' f M hM hf
      have hT2 : (∑ q₁' : Fin T, ∑ q₂' : Fin T,
            if q₁'.1 < q₂'.1 then
              trapdoorTransProb false (pairVec 0 p₂'.succ) (pairVec q₁'.succ q₂'.succ) false * f (off + 1 + q₁'.1) (q₂'.1 - q₁'.1)
            else 0) =
          (1 / 2 : ℝ) * ∑ q₁' : Fin T, ∑ q₂' : Fin T,
            if q₁'.1 < q₂'.1 then
              trapdoorTransProb true (oneVec p₂') (pairVec q₁' q₂') false * f (off + 1 + q₁'.1) (q₂'.1 - q₁'.1)
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        by_cases hlt : q₁'.1 < q₂'.1
        · rw [if_pos hlt, if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool,
            pairVec_zero_succ_zero, pairVec_succ_succ_zero, pairVec_tail_zero_succ,
            pairVec_tail_succ_succ, htab.2.2.2.2.2.1, htab.2.2.2.2.1]
          ring
        · simp [hlt]
      cases T with
      | zero => exact p₂'.elim0
      | succ T' =>
        revert hT1 hg_err hT2
        refine Fin.cases ?_ ?_ p₂'
        · intro hT1 hg_err hT2
          have hT2_eq : (∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1),
                if q₁'.1 < q₂'.1 then
                  trapdoorTransProb true (oneVec 0) (pairVec q₁' q₂') false * f (off + 1 + q₁'.1) (q₂'.1 - q₁'.1)
                else 0) =
              ∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (off + 1) (q₂''.1 + 1) := by
            rw [Fin.sum_univ_succ]
            have hrest0 : (∑ q₁'' : Fin T', ∑ q₂' : Fin (T' + 1),
                if q₁''.succ.1 < q₂'.1 then
                  trapdoorTransProb true (oneVec 0) (pairVec q₁''.succ q₂') false * f (off + 1 + q₁''.succ.1) (q₂'.1 - q₁''.succ.1)
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun q₁'' _ => Finset.sum_eq_zero fun q₂' _ => ?_
              by_cases hlt : q₁''.succ.1 < q₂'.1
              · rw [if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool, oneVec_zero_self]
                have hy0 : pairVec q₁''.succ q₂' 0 = false := by
                  simp only [pairVec, decide_eq_false_iff_not, not_or]
                  exact ⟨(Fin.succ_ne_zero _).symm, fun h => by subst h; simp at hlt⟩
                rw [hy0, htab.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.2.2.2.2.1]
                ring
              · rw [if_neg hlt]
            rw [hrest0, add_zero, Fin.sum_univ_succ]
            simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_pos,
              Nat.sub_zero, add_zero]
            refine Finset.sum_congr rfl fun q₂'' _ => ?_
            rw [trapdoorTransProb_succ, Fintype.sum_bool, oneVec_zero_self, pairVec_zero_succ_zero,
              oneVec_tail_zero, pairVec_tail_zero_succ, htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
              htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, trapdoorTransProb_held_singleton]
            ring
          have hT2_err : |(∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (off + 1) (q₂''.1 + 1)) -
              gTriple f (off + 1) 1| ≤ M * (1 / 2 : ℝ) ^ T' := by
            have hsum_r : (∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (off + 1) (q₂''.1 + 1)) =
                ∑ j ∈ Finset.range T', (1 / 2 : ℝ) ^ (j + 1) * f (off + 1) (1 + j) := by
              refine Finset.sum_nbij (fun q => q.1) (fun q _ => Finset.mem_range.mpr q.2)
                (fun _ _ _ _ h => Fin.ext h) (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
                (fun q _ => by rw [add_comm])
            rw [hsum_r]; unfold gTriple; rw [if_neg (by omega)]
            exact geom_trunc_approx 1 T' (f (off + 1)) M hM (fun k => hf (off + 1) k)
          have hu_1 : uTriple f (off + (0 : Fin (T' + 2)).1) ((0 : Fin (T' + 1)).succ.1 - (0 : Fin (T' + 2)).1) =
              (1 / 2 : ℝ) * gTriple f off 1 + (1 / 2 : ℝ) * gTriple f (off + 1) 1 := by
            simp only [Fin.val_zero, add_zero, Fin.val_succ, Nat.sub_zero, uTriple]; ring
          rw [hT1, hT2, hT2_eq, hu_1]
          have hsub_t : T' + 1 + 1 - (0 : Fin (T' + 1)).succ.1 = T' + 1 := by simp
          rw [hsub_t]
          have hrew : (1 / 2 : ℝ) * (∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec 0) (oneVec q₂') false * f off (q₂'.1 + 1)) +
              (1 / 2 : ℝ) * (∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (off + 1) (q₂''.1 + 1)) -
              ((1 / 2 : ℝ) * gTriple f off 1 + (1 / 2 : ℝ) * gTriple f (off + 1) 1) =
              (1 / 2 : ℝ) * ((∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec 0) (oneVec q₂') false * f off (q₂'.1 + 1)) - gTriple f off 1) +
              (1 / 2 : ℝ) * ((∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (off + 1) (q₂''.1 + 1)) - gTriple f (off + 1) 1) := by ring
          rw [hrew]
          have htri := abs_add_le
            ((1 / 2 : ℝ) * ((∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec 0) (oneVec q₂') false * f off (q₂'.1 + 1)) - gTriple f off 1))
            ((1 / 2 : ℝ) * ((∑ q₂'' : Fin T', (1 / 2 : ℝ) ^ (q₂''.1 + 1) * f (off + 1) (q₂''.1 + 1)) - gTriple f (off + 1) 1))
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
          simp only [Fin.val_zero, zero_add, Nat.sub_zero] at hg_err
          have hpowM : M * (1 / 2 : ℝ) ^ (T' + 1) = (1 / 2 : ℝ) * (M * (1 / 2 : ℝ) ^ T') := by
            rw [pow_succ']; ring
          have hnn : 0 ≤ M * (1 / 2 : ℝ) ^ (T' + 1) := by positivity
          linarith
        · intro p₂'' hT1 hg_err hT2
          have hswap : ∀ y : Fin (T' + 1) → Bool,
              trapdoorTransProb true (oneVec p₂''.succ) y false =
              trapdoorTransProb false (pairVec 0 p₂''.succ) y false := by
            intro y
            rw [trapdoorTransProb_swap_head (oneVec p₂''.succ) y false (oneVec_succ_zero p₂''),
              update_oneVec_succ]
          have hih := ih (off + 1) (by omega) (0 : Fin (T' + 1)) p₂''.succ (by simp)
          have hu_rec : uTriple f (off + (0 : Fin (T' + 2)).1) (p₂''.succ.succ.1 - (0 : Fin (T' + 2)).1) =
              (1 / 2 : ℝ) * gTriple f off (p₂''.succ.1 + 1) +
              (1 / 2 : ℝ) * uTriple f (off + 1 + (0 : Fin (T' + 1)).1) (p₂''.succ.1 - (0 : Fin (T' + 1)).1) := by
            simp only [Fin.val_zero, add_zero, Fin.val_succ, Nat.sub_zero, uTriple]; ring
          rw [hT1, hT2, hu_rec]
          simp_rw [hswap]
          have hsub_eq : T' + 1 + 1 - p₂''.succ.succ.1 = T' + 1 - p₂''.succ.1 := by simp
          rw [hsub_eq]
          have hrew : (1 / 2 : ℝ) * (∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec p₂''.succ) (oneVec q₂') false * f off (q₂'.1 + 1)) +
              (1 / 2 : ℝ) * (∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1), if q₁'.1 < q₂'.1 then
                trapdoorTransProb false (pairVec 0 p₂''.succ) (pairVec q₁' q₂') false * f (off + 1 + q₁'.1) (q₂'.1 - q₁'.1) else 0) -
              ((1 / 2 : ℝ) * gTriple f off (p₂''.succ.1 + 1) +
                (1 / 2 : ℝ) * uTriple f (off + 1 + (0 : Fin (T' + 1)).1) (p₂''.succ.1 - (0 : Fin (T' + 1)).1)) =
              (1 / 2 : ℝ) * ((∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec p₂''.succ) (oneVec q₂') false * f off (q₂'.1 + 1)) - gTriple f off (p₂''.succ.1 + 1)) +
              (1 / 2 : ℝ) * ((∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1), if q₁'.1 < q₂'.1 then
                trapdoorTransProb false (pairVec 0 p₂''.succ) (pairVec q₁' q₂') false * f (off + 1 + q₁'.1) (q₂'.1 - q₁'.1) else 0) -
                uTriple f (off + 1 + (0 : Fin (T' + 1)).1) (p₂''.succ.1 - (0 : Fin (T' + 1)).1)) := by ring
          rw [hrew]
          have htri := abs_add_le
            ((1 / 2 : ℝ) * ((∑ q₂' : Fin (T' + 1), trapdoorTransProb false (oneVec p₂''.succ) (oneVec q₂') false * f off (q₂'.1 + 1)) - gTriple f off (p₂''.succ.1 + 1)))
            ((1 / 2 : ℝ) * ((∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1), if q₁'.1 < q₂'.1 then
              trapdoorTransProb false (pairVec 0 p₂''.succ) (pairVec q₁' q₂') false * f (off + 1 + q₁'.1) (q₂'.1 - q₁'.1) else 0) -
              uTriple f (off + 1 + (0 : Fin (T' + 1)).1) (p₂''.succ.1 - (0 : Fin (T' + 1)).1)))
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
          have hnn : 0 ≤ M * (1 / 2 : ℝ) ^ (T' + 1 - p₂''.succ.1) := by positivity
          linarith
    · intro p₁'
      refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) ?_ p₂
      intro p₂' hp'
      have hp'' : p₁'.1 < p₂'.1 := by simp only [Fin.val_succ, Nat.add_lt_add_iff_right] at hp'; exact hp'
      have hT1_0 : (∑ q₂' : Fin T,
          trapdoorTransProb false (pairVec p₁'.succ p₂'.succ) (pairVec 0 q₂'.succ) false * f off (q₂'.1 + 1)) = 0 := by
        refine Finset.sum_eq_zero fun q₂' _ => ?_
        rw [trapdoorTransProb_succ, Fintype.sum_bool, pairVec_succ_succ_zero, pairVec_zero_succ_zero,
          htab.2.2.2.1, htab.2.2.1]; ring
      have hT2_eq : (∑ q₁' : Fin T, ∑ q₂' : Fin T,
          if q₁'.1 < q₂'.1 then
            trapdoorTransProb false (pairVec p₁'.succ p₂'.succ) (pairVec q₁'.succ q₂'.succ) false * f (off + 1 + q₁'.1) (q₂'.1 - q₁'.1)
          else 0) =
          ∑ q₁' : Fin T, ∑ q₂' : Fin T,
            if q₁'.1 < q₂'.1 then
              trapdoorTransProb false (pairVec p₁' p₂') (pairVec q₁' q₂') false * f (off + 1 + q₁'.1) (q₂'.1 - q₁'.1)
            else 0 := by
        refine Finset.sum_congr rfl fun q₁' _ => Finset.sum_congr rfl fun q₂' _ => ?_
        by_cases hlt : q₁'.1 < q₂'.1
        · rw [if_pos hlt, if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool,
            pairVec_succ_succ_zero, pairVec_succ_succ_zero, pairVec_tail_succ_succ,
            pairVec_tail_succ_succ, htab.2.1, htab.1]; ring
        · simp [hlt]
      rw [hT1_0, zero_add, hT2_eq]
      have harg1 : off + p₁'.succ.1 = off + 1 + p₁'.1 := by simp; omega
      have harg2 : p₂'.succ.1 - p₁'.succ.1 = p₂'.1 - p₁'.1 := by simp
      have harg3 : T + 1 - p₂'.succ.1 = T - p₂'.1 := by simp
      rw [harg1, harg2, harg3]
      exact ih (off + 1) (by omega) p₁' p₂' hp''

/-- Triple output expectation on finite horizon `T`:
For any `f : ℕ → ℕ → ℝ` with `|f i j| ≤ M`, starting from `s₀ = false` with input ones at
`p₁ < p₂ < p₃ < T` (`i = p₂ - p₁`, `j = p₃ - p₂`), the finite-horizon expectation of
`f (q₂ - q₁) (q₃ - q₂)` approximates `KTriple f i j` within `4 * M * (1/2)^(T - p₃)`. -/
lemma trapdoorTransProb_triple_expect_approx {T : ℕ} (p₁ p₂ p₃ : Fin T)
    (hp12 : p₁.1 < p₂.1) (hp23 : p₂.1 < p₃.1)
    (f : ℕ → ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ i j, |f i j| ≤ M) :
    |(∑ q₁ : Fin T, ∑ q₂ : Fin T, ∑ q₃ : Fin T,
        if q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 then
          trapdoorTransProb false (tripleVec p₁ p₂ p₃) (tripleVec q₁ q₂ q₃) false *
            f (q₂.1 - q₁.1) (q₃.1 - q₂.1)
        else 0) - KTriple f (p₂.1 - p₁.1) (p₃.1 - p₂.1)| ≤
      4 * M * (1 / 2 : ℝ) ^ (T - p₃.1) := by
  induction T with
  | zero => exact p₁.elim0
  | succ T ih =>
    have htab := stepTransProb_table
    have hsum_split : ∀ (x : Fin (T + 1) → Bool),
        (∑ q₁ : Fin (T + 1), ∑ q₂ : Fin (T + 1), ∑ q₃ : Fin (T + 1),
          if q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 then
            trapdoorTransProb false x (tripleVec q₁ q₂ q₃) false * f (q₂.1 - q₁.1) (q₃.1 - q₂.1)
          else 0) =
        (∑ q₂' : Fin T, ∑ q₃' : Fin T,
          if q₂'.1 < q₃'.1 then
            trapdoorTransProb false x (tripleVec 0 q₂'.succ q₃'.succ) false * f (1 + q₂'.1) (q₃'.1 - q₂'.1)
          else 0) +
        (∑ q₁' : Fin T, ∑ q₂' : Fin T, ∑ q₃' : Fin T,
          if q₁'.1 < q₂'.1 ∧ q₂'.1 < q₃'.1 then
            trapdoorTransProb false x (tripleVec q₁'.succ q₂'.succ q₃'.succ) false * f (q₂'.1 - q₁'.1) (q₃'.1 - q₂'.1)
          else 0) := by
      intro x
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [Fin.sum_univ_succ]
        have h0 : (∑ q₃ : Fin (T + 1),
            if (0 : Fin (T + 1)).1 < (0 : Fin (T + 1)).1 ∧ (0 : Fin (T + 1)).1 < q₃.1 then
              trapdoorTransProb false x (tripleVec 0 0 q₃) false * f ((0 : Fin (T + 1)).1 - (0 : Fin (T + 1)).1) (q₃.1 - (0 : Fin (T + 1)).1)
            else 0) = 0 := by simp
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, Nat.not_lt_zero, and_false, ↓reduceIte, zero_add,
          Nat.succ_pos, true_and, Nat.add_lt_add_iff_right, Nat.sub_zero, Nat.add_sub_add_right]
        refine Finset.sum_congr rfl fun q₃' _ => ?_
        by_cases hlt : q₂'.1 < q₃'.1
        · rw [if_pos hlt, if_pos hlt]; congr 2; omega
        · simp [hlt]
      · refine Finset.sum_congr rfl fun q₁' _ => ?_
        rw [Fin.sum_univ_succ]
        have h0 : (∑ q₃ : Fin (T + 1),
            if q₁'.succ.1 < (0 : Fin (T + 1)).1 ∧ (0 : Fin (T + 1)).1 < q₃.1 then
              trapdoorTransProb false x (tripleVec q₁'.succ 0 q₃) false * f ((0 : Fin (T + 1)).1 - q₁'.succ.1) (q₃.1 - (0 : Fin (T + 1)).1)
            else 0) = 0 := by simp
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, Nat.not_lt_zero, and_false, ↓reduceIte, zero_add,
          Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    rw [hsum_split]
    revert hp12 hp23
    refine Fin.cases ?_ ?_ p₁
    · refine Fin.cases (fun h _ => absurd h (Nat.lt_irrefl 0)) ?_ p₂
      intro p₂'
      refine Fin.cases (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ p₃
      intro p₃' _ hp23'
      have hp23'' : p₂'.1 < p₃'.1 := by simp only [Fin.val_succ, Nat.add_lt_add_iff_right] at hp23'; exact hp23'
      have hT1 : (∑ q₂' : Fin T, ∑ q₃' : Fin T,
            if q₂'.1 < q₃'.1 then
              trapdoorTransProb false (tripleVec 0 p₂'.succ p₃'.succ) (tripleVec 0 q₂'.succ q₃'.succ) false *
                f (1 + q₂'.1) (q₃'.1 - q₂'.1)
            else 0) =
          (1 / 2 : ℝ) * ∑ q₂' : Fin T, ∑ q₃' : Fin T,
            if q₂'.1 < q₃'.1 then
              trapdoorTransProb false (pairVec p₂' p₃') (pairVec q₂' q₃') false * f (1 + q₂'.1) (q₃'.1 - q₂'.1)
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₃' _ => ?_
        by_cases hlt : q₂'.1 < q₃'.1
        · rw [if_pos hlt, if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool,
            tripleVec_zero_succ_succ_zero, tripleVec_zero_succ_succ_zero,
            tripleVec_tail_zero_succ_succ, tripleVec_tail_zero_succ_succ,
            htab.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.1]; ring
        · simp [hlt]
      have hu_err := trapdoorTransProb_uTriple_approx 1 le_rfl p₂' p₃' hp23'' f M hM hf
      have hT2 : (∑ q₁' : Fin T, ∑ q₂' : Fin T, ∑ q₃' : Fin T,
            if q₁'.1 < q₂'.1 ∧ q₂'.1 < q₃'.1 then
              trapdoorTransProb false (tripleVec 0 p₂'.succ p₃'.succ) (tripleVec q₁'.succ q₂'.succ q₃'.succ) false *
                f (q₂'.1 - q₁'.1) (q₃'.1 - q₂'.1)
            else 0) =
          (1 / 2 : ℝ) * ∑ q₁' : Fin T, ∑ q₂' : Fin T, ∑ q₃' : Fin T,
            if q₁'.1 < q₂'.1 ∧ q₂'.1 < q₃'.1 then
              trapdoorTransProb true (pairVec p₂' p₃') (tripleVec q₁' q₂' q₃') false *
                f (q₂'.1 - q₁'.1) (q₃'.1 - q₂'.1)
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₃' _ => ?_
        by_cases hlt : q₁'.1 < q₂'.1 ∧ q₂'.1 < q₃'.1
        · rw [if_pos hlt, if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool,
            tripleVec_zero_succ_succ_zero, tripleVec_succ_succ_succ_zero,
            tripleVec_tail_zero_succ_succ, tripleVec_tail_succ_succ_succ,
            htab.2.2.2.2.2.1, htab.2.2.2.2.1]; ring
        · rw [if_neg hlt, if_neg hlt]; ring
      cases T with
      | zero => exact p₂'.elim0
      | succ T' =>
        revert hp23'' hT1 hu_err hT2
        refine Fin.cases ?_ ?_ p₂'
        · -- `p₂' = 0` (`i = 1`): `p₃' = p₃''.succ`
          refine Fin.cases (fun h => absurd h (Nat.lt_irrefl 0)) ?_ p₃'
          intro p₃'' _ hT1 hu_err hT2
          -- At step 1: `s₁ = true`, input `pairVec 0 p₃''.succ` (`x₀ = 1`) must emit `1` (`q₁' = 0, s₂ = true`) w.p. 1!
          have hT2_step : (∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1), ∑ q₃' : Fin (T' + 1),
                if q₁'.1 < q₂'.1 ∧ q₂'.1 < q₃'.1 then
                  trapdoorTransProb true (pairVec 0 p₃''.succ) (tripleVec q₁' q₂' q₃') false *
                    f (q₂'.1 - q₁'.1) (q₃'.1 - q₂'.1)
                else 0) =
              ∑ q₂'' : Fin T', ∑ q₃'' : Fin T',
                if q₂''.1 < q₃''.1 then
                  trapdoorTransProb true (oneVec p₃'') (pairVec q₂'' q₃'') false *
                    f (1 + q₂''.1) (q₃''.1 - q₂''.1)
                else 0 := by
            rw [Fin.sum_univ_succ]
            have hrest0 : (∑ q₁'' : Fin T', ∑ q₂' : Fin (T' + 1), ∑ q₃' : Fin (T' + 1),
                if q₁''.succ.1 < q₂'.1 ∧ q₂'.1 < q₃'.1 then
                  trapdoorTransProb true (pairVec 0 p₃''.succ) (tripleVec q₁''.succ q₂' q₃') false *
                    f (q₂'.1 - q₁''.succ.1) (q₃'.1 - q₂'.1)
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun q₁'' _ => Finset.sum_eq_zero fun q₂' _ => Finset.sum_eq_zero fun q₃' _ => ?_
              by_cases hlt : q₁''.succ.1 < q₂'.1 ∧ q₂'.1 < q₃'.1
              · rw [if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool, pairVec_zero_succ_zero]
                have hy0 : tripleVec q₁''.succ q₂' q₃' 0 = false := by
                  simp only [tripleVec, decide_eq_false_iff_not, not_or]
                  exact ⟨(Fin.succ_ne_zero _).symm, fun h => by subst h; simp at hlt, fun h => by subst h; simp at hlt⟩
                rw [hy0, htab.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
              · rw [if_neg hlt]
            rw [hrest0, add_zero, Fin.sum_univ_succ]
            have h0 : (∑ q₃' : Fin (T' + 1),
                if (0 : Fin (T' + 1)).1 < (0 : Fin (T' + 1)).1 ∧ (0 : Fin (T' + 1)).1 < q₃'.1 then
                  trapdoorTransProb true (pairVec 0 p₃''.succ) (tripleVec 0 0 q₃') false *
                    f ((0 : Fin (T' + 1)).1 - (0 : Fin (T' + 1)).1) (q₃'.1 - (0 : Fin (T' + 1)).1)
                else 0) = 0 := by simp
            rw [h0, zero_add]
            refine Finset.sum_congr rfl fun q₂'' _ => ?_
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, Fin.val_succ, Nat.not_lt_zero, and_false, ↓reduceIte, zero_add,
              Nat.succ_pos, true_and, Nat.add_lt_add_iff_right, Nat.sub_zero, Nat.add_sub_add_right]
            refine Finset.sum_congr rfl fun q₃'' _ => ?_
            by_cases hlt : q₂''.1 < q₃''.1
            · rw [if_pos hlt, if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool,
                pairVec_zero_succ_zero, tripleVec_zero_succ_succ_zero, pairVec_tail_zero_succ,
                tripleVec_tail_zero_succ_succ, htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
                htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              have harg : q₂''.1 + 1 = 1 + q₂''.1 := by omega
              rw [harg]; ring
            · simp [hlt]
          cases T' with
          | zero => exact p₃''.elim0
          | succ T'' =>
            revert hT1 hu_err hT2 hT2_step
            refine Fin.cases ?_ ?_ p₃''
            · -- `p₃'' = 0` (`i = 1, j = 1`):
              intro hT1 hu_err hT2 hT2_step
              have hT2_eq : (∑ q₂'' : Fin (T'' + 1), ∑ q₃'' : Fin (T'' + 1),
                    if q₂''.1 < q₃''.1 then
                      trapdoorTransProb true (oneVec 0) (pairVec q₂'' q₃'') false * f (1 + q₂''.1) (q₃''.1 - q₂''.1)
                    else 0) =
                  ∑ q₃''' : Fin T'', (1 / 2 : ℝ) ^ (q₃'''.1 + 1) * f 1 (q₃'''.1 + 1) := by
                rw [Fin.sum_univ_succ]
                have hrest0 : (∑ q₂''' : Fin T'', ∑ q₃'' : Fin (T'' + 1),
                    if q₂'''.succ.1 < q₃''.1 then
                      trapdoorTransProb true (oneVec 0) (pairVec q₂'''.succ q₃'') false * f (1 + q₂'''.succ.1) (q₃''.1 - q₂'''.succ.1)
                    else 0) = 0 := by
                  refine Finset.sum_eq_zero fun q₂''' _ => Finset.sum_eq_zero fun q₃'' _ => ?_
                  by_cases hlt : q₂'''.succ.1 < q₃''.1
                  · rw [if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool, oneVec_zero_self]
                    have hy0 : pairVec q₂'''.succ q₃'' 0 = false := by
                      simp only [pairVec, decide_eq_false_iff_not, not_or]
                      exact ⟨(Fin.succ_ne_zero _).symm, fun h => by subst h; simp at hlt⟩
                    rw [hy0, htab.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
                  · rw [if_neg hlt]
                rw [hrest0, add_zero, Fin.sum_univ_succ]
                simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_pos,
                  Nat.sub_zero, add_zero]
                refine Finset.sum_congr rfl fun q₃''' _ => ?_
                rw [trapdoorTransProb_succ, Fintype.sum_bool, oneVec_zero_self, pairVec_zero_succ_zero,
                  oneVec_tail_zero, pairVec_tail_zero_succ, htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
                  htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, trapdoorTransProb_held_singleton]; ring
              have hg_err : |(∑ q₃''' : Fin T'', (1 / 2 : ℝ) ^ (q₃'''.1 + 1) * f 1 (q₃'''.1 + 1)) -
                  gTriple f 1 1| ≤ M * (1 / 2 : ℝ) ^ T'' := by
                have hsum_r : (∑ q₃''' : Fin T'', (1 / 2 : ℝ) ^ (q₃'''.1 + 1) * f 1 (q₃'''.1 + 1)) =
                    ∑ j ∈ Finset.range T'', (1 / 2 : ℝ) ^ (j + 1) * f 1 (1 + j) := by
                  refine Finset.sum_nbij (fun q => q.1) (fun q _ => Finset.mem_range.mpr q.2)
                    (fun _ _ _ _ h => Fin.ext h) (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
                    (fun q _ => by rw [add_comm])
                rw [hsum_r]; unfold gTriple; rw [if_neg (by norm_num)]
                exact geom_trunc_approx 1 T'' (f 1) M hM (fun k => hf 1 k)
              have hK_11 : KTriple f ((0 : Fin (T'' + 2)).succ.1 - (0 : Fin (T'' + 3)).1)
                  ((0 : Fin (T'' + 1)).succ.succ.1 - (0 : Fin (T'' + 2)).succ.1) =
                  (1 / 2 : ℝ) * uTriple f 1 1 + (1 / 2 : ℝ) * gTriple f 1 1 := by
                simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.add_sub_add_right, KTriple]; ring
              rw [hT1, hT2, hT2_step, hT2_eq, hK_11]
              have hsub_t : T'' + 1 + 1 + 1 - (0 : Fin (T'' + 1)).succ.succ.1 = T'' + 1 := by
                simp only [Fin.val_succ, Fin.val_zero]; omega
              rw [hsub_t]
              simp only [Fin.val_zero, Fin.val_succ, add_zero, Nat.sub_zero] at hu_err
              have hsub_u : T'' + 1 + 1 - 1 = T'' + 1 := by omega
              rw [hsub_u] at hu_err
              have hrew : (1 / 2 : ℝ) * (∑ q₂' : Fin (T'' + 2), ∑ q₃' : Fin (T'' + 2), if q₂'.1 < q₃'.1 then
                    trapdoorTransProb false (pairVec 0 (0 : Fin (T'' + 1)).succ) (pairVec q₂' q₃') false * f (1 + q₂'.1) (q₃'.1 - q₂'.1) else 0) +
                  (1 / 2 : ℝ) * (∑ q₃''' : Fin T'', (1 / 2 : ℝ) ^ (q₃'''.1 + 1) * f 1 (q₃'''.1 + 1)) -
                  ((1 / 2 : ℝ) * uTriple f 1 1 + (1 / 2 : ℝ) * gTriple f 1 1) =
                  (1 / 2 : ℝ) * ((∑ q₂' : Fin (T'' + 2), ∑ q₃' : Fin (T'' + 2), if q₂'.1 < q₃'.1 then
                    trapdoorTransProb false (pairVec 0 (0 : Fin (T'' + 1)).succ) (pairVec q₂' q₃') false * f (1 + q₂'.1) (q₃'.1 - q₂'.1) else 0) - uTriple f 1 1) +
                  (1 / 2 : ℝ) * ((∑ q₃''' : Fin T'', (1 / 2 : ℝ) ^ (q₃'''.1 + 1) * f 1 (q₃'''.1 + 1)) - gTriple f 1 1) := by ring
              rw [hrew]
              have htri := abs_add_le
                ((1 / 2 : ℝ) * ((∑ q₂' : Fin (T'' + 2), ∑ q₃' : Fin (T'' + 2), if q₂'.1 < q₃'.1 then
                  trapdoorTransProb false (pairVec 0 (0 : Fin (T'' + 1)).succ) (pairVec q₂' q₃') false * f (1 + q₂'.1) (q₃'.1 - q₂'.1) else 0) - uTriple f 1 1))
                ((1 / 2 : ℝ) * ((∑ q₃''' : Fin T'', (1 / 2 : ℝ) ^ (q₃'''.1 + 1) * f 1 (q₃'''.1 + 1)) - gTriple f 1 1))
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
              have hpowM : M * (1 / 2 : ℝ) ^ (T'' + 1) = (1 / 2 : ℝ) * (M * (1 / 2 : ℝ) ^ T'') := by
                rw [pow_succ']; ring
              have hnn : 0 ≤ M * (1 / 2 : ℝ) ^ (T'' + 1) := by positivity
              linarith
            · -- `p₃'' = p₃'''.succ` (`i = 1, j = p₃'''.1 + 2 ≥ 2`): swap head + `uTriple_approx`!
              intro p₃''' hT1 hu_err hT2 hT2_step
              have hswap : ∀ y : Fin (T'' + 1) → Bool,
                  trapdoorTransProb true (oneVec p₃'''.succ) y false =
                  trapdoorTransProb false (pairVec 0 p₃'''.succ) y false := by
                intro y
                rw [trapdoorTransProb_swap_head (oneVec p₃'''.succ) y false (oneVec_succ_zero p₃'''),
                  update_oneVec_succ]
              have hu2_err := trapdoorTransProb_uTriple_approx 1 le_rfl (0 : Fin (T'' + 1)) p₃'''.succ (by simp) f M hM hf
              have hK_1j : KTriple f ((0 : Fin (T'' + 2)).succ.1 - (0 : Fin (T'' + 3)).1)
                  (p₃'''.succ.succ.succ.1 - (0 : Fin (T'' + 2)).succ.1) =
                  (1 / 2 : ℝ) * uTriple f 1 (p₃'''.1 + 2) + (1 / 2 : ℝ) * uTriple f 1 (p₃'''.1 + 1) := by
                simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.add_sub_add_right, KTriple]; ring
              rw [hT1, hT2, hT2_step, hK_1j]
              simp_rw [hswap]
              have hsub_t : T'' + 1 + 1 + 1 - p₃'''.succ.succ.succ.1 = T'' + 1 - p₃'''.succ.1 := by simp
              rw [hsub_t]
              simp only [Fin.val_zero, Fin.val_succ, add_zero, Nat.sub_zero] at hu_err hu2_err
              have hsub_u1 : T'' + 1 + 1 - (p₃'''.1 + 1 + 1) = T'' + 1 - (p₃'''.1 + 1) := by omega
              rw [hsub_u1] at hu_err
              have hrew : (1 / 2 : ℝ) * (∑ q₂' : Fin (T'' + 2), ∑ q₃' : Fin (T'' + 2), if q₂'.1 < q₃'.1 then
                    trapdoorTransProb false (pairVec 0 p₃'''.succ.succ) (pairVec q₂' q₃') false * f (1 + q₂'.1) (q₃'.1 - q₂'.1) else 0) +
                  (1 / 2 : ℝ) * (∑ q₂'' : Fin (T'' + 1), ∑ q₃'' : Fin (T'' + 1), if q₂''.1 < q₃''.1 then
                    trapdoorTransProb false (pairVec 0 p₃'''.succ) (pairVec q₂'' q₃'') false * f (1 + q₂''.1) (q₃''.1 - q₂''.1) else 0) -
                  ((1 / 2 : ℝ) * uTriple f 1 (p₃'''.1 + 2) + (1 / 2 : ℝ) * uTriple f 1 (p₃'''.1 + 1)) =
                  (1 / 2 : ℝ) * ((∑ q₂' : Fin (T'' + 2), ∑ q₃' : Fin (T'' + 2), if q₂'.1 < q₃'.1 then
                    trapdoorTransProb false (pairVec 0 p₃'''.succ.succ) (pairVec q₂' q₃') false * f (1 + q₂'.1) (q₃'.1 - q₂'.1) else 0) - uTriple f 1 (p₃'''.1 + 2)) +
                  (1 / 2 : ℝ) * ((∑ q₂'' : Fin (T'' + 1), ∑ q₃'' : Fin (T'' + 1), if q₂''.1 < q₃''.1 then
                    trapdoorTransProb false (pairVec 0 p₃'''.succ) (pairVec q₂'' q₃'') false * f (1 + q₂''.1) (q₃''.1 - q₂''.1) else 0) - uTriple f 1 (p₃'''.1 + 1)) := by ring
              rw [hrew]
              have htri := abs_add_le
                ((1 / 2 : ℝ) * ((∑ q₂' : Fin (T'' + 2), ∑ q₃' : Fin (T'' + 2), if q₂'.1 < q₃'.1 then
                  trapdoorTransProb false (pairVec 0 p₃'''.succ.succ) (pairVec q₂' q₃') false * f (1 + q₂'.1) (q₃'.1 - q₂'.1) else 0) - uTriple f 1 (p₃'''.1 + 2)))
                ((1 / 2 : ℝ) * ((∑ q₂'' : Fin (T'' + 1), ∑ q₃'' : Fin (T'' + 1), if q₂''.1 < q₃''.1 then
                  trapdoorTransProb false (pairVec 0 p₃'''.succ) (pairVec q₂'' q₃'') false * f (1 + q₂''.1) (q₃''.1 - q₂''.1) else 0) - uTriple f 1 (p₃'''.1 + 1)))
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
              have hnn : 0 ≤ M * (1 / 2 : ℝ) ^ (T'' + 1 - (p₃'''.1 + 1)) := by positivity
              simp only [Fin.val_succ] at htri ⊢
              linarith
        · -- `p₂' = p₂''.succ` (`i = p₂''.1 + 2 ≥ 2`): swap head + `ih`!
          intro p₂''
          refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) ?_ p₃'
          intro p₃'' hp23''' hT1 hu_err hT2
          have hswap : ∀ y : Fin (T' + 1) → Bool,
              trapdoorTransProb true (pairVec p₂''.succ p₃''.succ) y false =
              trapdoorTransProb false (tripleVec 0 p₂''.succ p₃''.succ) y false := by
            intro y
            rw [trapdoorTransProb_swap_head (pairVec p₂''.succ p₃''.succ) y false (pairVec_succ_succ_zero p₂'' p₃''),
              update_pairVec_succ_succ]
          have hih := ih (0 : Fin (T' + 1)) p₂''.succ p₃''.succ (by simp) hp23'''
          have hK_rec : KTriple f (p₂''.succ.succ.1 - (0 : Fin (T' + 2)).1)
              (p₃''.succ.succ.1 - p₂''.succ.succ.1) =
              (1 / 2 : ℝ) * uTriple f (1 + p₂''.succ.1) (p₃''.succ.1 - p₂''.succ.1) +
              (1 / 2 : ℝ) * KTriple f (p₂''.succ.1 - (0 : Fin (T' + 1)).1) (p₃''.succ.1 - p₂''.succ.1) := by
            have h1 : p₂''.succ.succ.1 - (0 : Fin (T' + 2)).1 = p₂''.1 + 2 := by simp
            have h2 : p₂''.succ.1 - (0 : Fin (T' + 1)).1 = p₂''.1 + 1 := by simp
            have h3 : 1 + p₂''.succ.1 = p₂''.1 + 2 := by simp; omega
            have h4 : p₃''.succ.succ.1 - p₂''.succ.succ.1 = p₃''.succ.1 - p₂''.succ.1 := by simp
            rw [h1, h2, h3, h4]; simp only [KTriple]; ring
          rw [hT1, hT2, hK_rec]
          simp_rw [hswap]
          have hsub_t : T' + 1 + 1 - p₃''.succ.succ.1 = T' + 1 - p₃''.succ.1 := by simp
          rw [hsub_t]
          have hrew : (1 / 2 : ℝ) * (∑ q₂' : Fin (T' + 1), ∑ q₃' : Fin (T' + 1), if q₂'.1 < q₃'.1 then
                trapdoorTransProb false (pairVec p₂''.succ p₃''.succ) (pairVec q₂' q₃') false * f (1 + q₂'.1) (q₃'.1 - q₂'.1) else 0) +
              (1 / 2 : ℝ) * (∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1), ∑ q₃' : Fin (T' + 1), if q₁'.1 < q₂'.1 ∧ q₂'.1 < q₃'.1 then
                trapdoorTransProb false (tripleVec 0 p₂''.succ p₃''.succ) (tripleVec q₁' q₂' q₃') false * f (q₂'.1 - q₁'.1) (q₃'.1 - q₂'.1) else 0) -
              ((1 / 2 : ℝ) * uTriple f (1 + p₂''.succ.1) (p₃''.succ.1 - p₂''.succ.1) +
                (1 / 2 : ℝ) * KTriple f (p₂''.succ.1 - (0 : Fin (T' + 1)).1) (p₃''.succ.1 - p₂''.succ.1)) =
              (1 / 2 : ℝ) * ((∑ q₂' : Fin (T' + 1), ∑ q₃' : Fin (T' + 1), if q₂'.1 < q₃'.1 then
                trapdoorTransProb false (pairVec p₂''.succ p₃''.succ) (pairVec q₂' q₃') false * f (1 + q₂'.1) (q₃'.1 - q₂'.1) else 0) -
                uTriple f (1 + p₂''.succ.1) (p₃''.succ.1 - p₂''.succ.1)) +
              (1 / 2 : ℝ) * ((∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1), ∑ q₃' : Fin (T' + 1), if q₁'.1 < q₂'.1 ∧ q₂'.1 < q₃'.1 then
                trapdoorTransProb false (tripleVec 0 p₂''.succ p₃''.succ) (tripleVec q₁' q₂' q₃') false * f (q₂'.1 - q₁'.1) (q₃'.1 - q₂'.1) else 0) -
                KTriple f (p₂''.succ.1 - (0 : Fin (T' + 1)).1) (p₃''.succ.1 - p₂''.succ.1)) := by ring
          rw [hrew]
          have htri := abs_add_le
            ((1 / 2 : ℝ) * ((∑ q₂' : Fin (T' + 1), ∑ q₃' : Fin (T' + 1), if q₂'.1 < q₃'.1 then
              trapdoorTransProb false (pairVec p₂''.succ p₃''.succ) (pairVec q₂' q₃') false * f (1 + q₂'.1) (q₃'.1 - q₂'.1) else 0) -
              uTriple f (1 + p₂''.succ.1) (p₃''.succ.1 - p₂''.succ.1)))
            ((1 / 2 : ℝ) * ((∑ q₁' : Fin (T' + 1), ∑ q₂' : Fin (T' + 1), ∑ q₃' : Fin (T' + 1), if q₁'.1 < q₂'.1 ∧ q₂'.1 < q₃'.1 then
              trapdoorTransProb false (tripleVec 0 p₂''.succ p₃''.succ) (tripleVec q₁' q₂' q₃') false * f (q₂'.1 - q₁'.1) (q₃'.1 - q₂'.1) else 0) -
              KTriple f (p₂''.succ.1 - (0 : Fin (T' + 1)).1) (p₃''.succ.1 - p₂''.succ.1)))
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
          have hnn : 0 ≤ M * (1 / 2 : ℝ) ^ (T' + 1 - p₃''.succ.1) := by positivity
          linarith
    · -- `p₁ = p₁'.succ, p₂ = p₂'.succ, p₃ = p₃'.succ`: step 0 is `0 → 0` w.p. 1, recurse!
      intro p₁'
      refine Fin.cases (fun h _ => absurd h (Nat.not_lt_zero _)) ?_ p₂
      intro p₂'
      refine Fin.cases (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ p₃
      intro p₃' hp12' hp23'
      have hp12'' : p₁'.1 < p₂'.1 := by simp only [Fin.val_succ, Nat.add_lt_add_iff_right] at hp12'; exact hp12'
      have hp23'' : p₂'.1 < p₃'.1 := by simp only [Fin.val_succ, Nat.add_lt_add_iff_right] at hp23'; exact hp23'
      have hT1_0 : (∑ q₂' : Fin T, ∑ q₃' : Fin T,
          if q₂'.1 < q₃'.1 then
            trapdoorTransProb false (tripleVec p₁'.succ p₂'.succ p₃'.succ) (tripleVec 0 q₂'.succ q₃'.succ) false *
              f (1 + q₂'.1) (q₃'.1 - q₂'.1)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun q₂' _ => Finset.sum_eq_zero fun q₃' _ => ?_
        by_cases hlt : q₂'.1 < q₃'.1
        · rw [if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool,
            tripleVec_succ_succ_succ_zero, tripleVec_zero_succ_succ_zero, htab.2.2.2.1, htab.2.2.1]; ring
        · rw [if_neg hlt]
      have hT2_eq : (∑ q₁' : Fin T, ∑ q₂' : Fin T, ∑ q₃' : Fin T,
          if q₁'.1 < q₂'.1 ∧ q₂'.1 < q₃'.1 then
            trapdoorTransProb false (tripleVec p₁'.succ p₂'.succ p₃'.succ) (tripleVec q₁'.succ q₂'.succ q₃'.succ) false *
              f (q₂'.1 - q₁'.1) (q₃'.1 - q₂'.1)
          else 0) =
          ∑ q₁' : Fin T, ∑ q₂' : Fin T, ∑ q₃' : Fin T,
            if q₁'.1 < q₂'.1 ∧ q₂'.1 < q₃'.1 then
              trapdoorTransProb false (tripleVec p₁' p₂' p₃') (tripleVec q₁' q₂' q₃') false *
                f (q₂'.1 - q₁'.1) (q₃'.1 - q₂'.1)
            else 0 := by
        refine Finset.sum_congr rfl fun q₁' _ => Finset.sum_congr rfl fun q₂' _ => Finset.sum_congr rfl fun q₃' _ => ?_
        by_cases hlt : q₁'.1 < q₂'.1 ∧ q₂'.1 < q₃'.1
        · rw [if_pos hlt, if_pos hlt, trapdoorTransProb_succ, Fintype.sum_bool,
            tripleVec_succ_succ_succ_zero, tripleVec_succ_succ_succ_zero,
            tripleVec_tail_succ_succ_succ, tripleVec_tail_succ_succ_succ, htab.2.1, htab.1]; ring
        · rw [if_neg hlt, if_neg hlt]
      rw [hT1_0, zero_add, hT2_eq]
      have hsub1 : p₂'.succ.1 - p₁'.succ.1 = p₂'.1 - p₁'.1 := by simp
      have hsub2 : p₃'.succ.1 - p₂'.succ.1 = p₃'.1 - p₂'.1 := by simp
      have hsub3 : T + 1 - p₃'.succ.1 = T - p₃'.1 := by simp
      rw [hsub1, hsub2, hsub3]
      exact ih p₁' p₂' p₃' hp12'' hp23''

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
