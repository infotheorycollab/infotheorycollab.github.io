import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import InfoTheory.PaperProofs.IsingChannelCapacityBracketSupport.DualBound

/-! # Birch-Type Lower Bound for Stationary Order-`μ` Markov Inputs (Lemma 2)

Formalizes Lemma 2 of the Ising channel capacity bracket manuscript:
For every stationary order-`μ` Markov input `X` (`μ ≥ 1`) with context process
`S_t = X_{t-μ+1}^t` and flip probability `p_f = Pr(X_1 ≠ X_0)`, and every `k ≥ 1`,
`liminf_{n → ∞} (1/n) max_{P} I(X₁ⁿ; Y₁ⁿ) ≥ H(Y_{k+1} | Y₂ᵏ, S₁) - p_f`.
-/

namespace InfoTheory.PaperProofs.IsingChannelCapacityBracket

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Filter Topology

private lemma probDist_eq' {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

private lemma probDist_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  apply probDist_eq'; intro c
  simp only [ProbDist.map, Function.comp_apply]
  have h1 : ∑ b : β, (if g b = c then ∑ a : α, if f a = b then P.pmf a else 0 else 0) =
      ∑ a : α, ∑ b : β, if g b = c then (if f a = b then P.pmf a else 0) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    by_cases hgb : g b = c <;> simp [hgb]
  rw [h1]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne; split_ifs <;> simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_map_id {α : Type*} [Fintype α] (P : ProbDist α) :
    P.map id = P := by
  classical
  apply probDist_eq'; intro a
  simp only [ProbDist.map, id_eq]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_snd_eq_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.snd = P.map Prod.snd := by
  classical
  apply probDist_eq'; intro b
  simp only [ProbDist.snd, ProbDist.map]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Stationary Order-`μ` Markov Input -/

/-- Context shift: drop the oldest bit of `s ∈ {0,1}^μ` and append the new bit `b`. -/
def nextContext {μ : ℕ} (s : Fin μ → Bool) (b : Bool) : Fin μ → Bool :=
  fun i => if h : i.val + 1 < μ then s ⟨i.val + 1, h⟩ else b

/-- The most recent bit `X_t` of a context `S_t = X_{t-μ+1}^t` (`μ ≥ 1`). -/
def lastBit {μ : ℕ} (hμ : 1 ≤ μ) (s : Fin μ → Bool) : Bool :=
  s ⟨μ - 1, by omega⟩

@[simp] lemma lastBit_nextContext {μ : ℕ} (hμ : 1 ≤ μ) (s : Fin μ → Bool) (b : Bool) :
    lastBit hμ (nextContext s b) = b := by
  unfold lastBit nextContext
  have hnot : ¬ (μ - 1 + 1 < μ) := by omega
  simp [hnot]

/-- A stationary order-`μ` Markov input (`μ ≥ 1`) with kernel `K : {0,1}^μ → [0,1]`
    and stationary context law `stat`. -/
structure StationaryMarkovInput (μ : ℕ) (hμ : 1 ≤ μ) where
  kernel : (Fin μ → Bool) → ℝ
  kernel_nonneg : ∀ s, 0 ≤ kernel s
  kernel_le_one : ∀ s, kernel s ≤ 1
  stat : ProbDist (Fin μ → Bool)
  stationary : ∀ s' : Fin μ → Bool,
    ∑ s : Fin μ → Bool, ∑ b : Bool,
      (if nextContext s b = s' then
        stat.pmf s * (if b then kernel s else 1 - kernel s)
      else 0) = stat.pmf s'

/-- Transition probability `Pr(X_{t+1} = b | S_t = s)` under `M`. -/
noncomputable def StationaryMarkovInput.bitProb {μ : ℕ} {hμ : 1 ≤ μ}
    (M : StationaryMarkovInput μ hμ) (s : Fin μ → Bool) (b : Bool) : ℝ :=
  if b then M.kernel s else 1 - M.kernel s

lemma StationaryMarkovInput.bitProb_nonneg {μ : ℕ} {hμ : 1 ≤ μ}
    (M : StationaryMarkovInput μ hμ) (s : Fin μ → Bool) (b : Bool) :
    0 ≤ M.bitProb s b := by
  unfold bitProb
  cases b
  · simp; linarith [M.kernel_le_one s]
  · simp; exact M.kernel_nonneg s

lemma StationaryMarkovInput.bitProb_sum_one {μ : ℕ} {hμ : 1 ≤ μ}
    (M : StationaryMarkovInput μ hμ) (s : Fin μ → Bool) :
    ∑ b : Bool, M.bitProb s b = 1 := by
  simp [bitProb]

/-- Stationary flip probability `p_f = Pr(X_1 ≠ X_0)`. -/
noncomputable def StationaryMarkovInput.flipProb {μ : ℕ} {hμ : 1 ≤ μ}
    (M : StationaryMarkovInput μ hμ) : ℝ :=
  ∑ s : Fin μ → Bool, ∑ b : Bool,
    M.stat.pmf s * M.bitProb s b * (if lastBit hμ s = b then (0 : ℝ) else 1)

/-- Auxiliary recursion for context trajectory. -/
def ctxTrajAux {μ L : ℕ} (s1 : Fin μ → Bool) (x : Fin L → Bool) :
    (j : ℕ) → j ≤ L → (Fin μ → Bool)
  | 0, _ => s1
  | j + 1, hj => nextContext (ctxTrajAux s1 x j (by omega)) (x ⟨j, by omega⟩)

/-- Context trajectory `S_1, S_2, ..., S_{L+1}` starting from `s1` and driven by bits `x : Fin L → Bool`. -/
def ctxTraj {μ L : ℕ} (s1 : Fin μ → Bool) (x : Fin L → Bool) (t : Fin (L + 1)) : Fin μ → Bool :=
  ctxTrajAux s1 x t.val (Nat.lt_succ_iff.mp t.isLt)

@[simp] lemma ctxTraj_zero {μ L : ℕ} (s1 : Fin μ → Bool) (x : Fin L → Bool) :
    ctxTraj s1 x 0 = s1 := rfl

@[simp] lemma ctxTraj_succ {μ L : ℕ} (s1 : Fin μ → Bool) (x : Fin L → Bool) (t : Fin L) :
    ctxTraj s1 x t.succ = nextContext (ctxTraj s1 x t.castSucc) (x t) := rfl

lemma lastBit_ctxTraj_succ {μ L : ℕ} (hμ : 1 ≤ μ) (s1 : Fin μ → Bool) (x : Fin L → Bool)
    (t : Fin L) : lastBit hμ (ctxTraj s1 x t.succ) = x t := by
  rw [ctxTraj_succ, lastBit_nextContext]

/-- Conditional probability of `(X_2^{L+1}, Y_2^{L+1}) = (x, y)` given `S_1 = s1`. -/
noncomputable def condChainProb {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    (L : ℕ) (s1 : Fin μ → Bool) (x y : Fin L → Bool) : ℝ :=
  ∏ t : Fin L, M.bitProb (ctxTraj s1 x t.castSucc) (x t) *
    isingStep (lastBit hμ (ctxTraj s1 x t.castSucc)) (x t) (y t)

lemma condChainProb_nonneg {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    (L : ℕ) (s1 : Fin μ → Bool) (x y : Fin L → Bool) :
    0 ≤ condChainProb M L s1 x y :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (M.bitProb_nonneg _ _) (isingStep_nonneg _ _ _)

lemma condChainProb_succ {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    (L : ℕ) (s1 : Fin μ → Bool) (x0 y0 : Bool) (xTail yTail : Fin L → Bool) :
    condChainProb M (L + 1) s1 (Fin.cons x0 xTail) (Fin.cons y0 yTail) =
      M.bitProb s1 x0 * isingStep (lastBit hμ s1) x0 y0 *
        condChainProb M L (nextContext s1 x0) xTail yTail := by
  unfold condChainProb
  rw [Fin.prod_univ_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  have hctx : ∀ k : Fin (L + 1),
      ctxTraj s1 (Fin.cons x0 xTail) k.succ = ctxTraj (nextContext s1 x0) xTail k := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ j ih =>
      simp only [ctxTraj_succ, Fin.cons_succ]
      rw [← ih]
      rfl
  have hcast : t.succ.castSucc = t.castSucc.succ := rfl
  rw [hcast, hctx t.castSucc]
  simp

lemma condChainProb_sum_one {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    (L : ℕ) (s1 : Fin μ → Bool) :
    ∑ p : (Fin L → Bool) × (Fin L → Bool), condChainProb M L s1 p.1 p.2 = 1 := by
  induction L generalizing s1 with
  | zero =>
    simp [condChainProb]
  | succ L ih =>
    let e : ((Fin (L + 1) → Bool) × (Fin (L + 1) → Bool)) ≃
        (Bool × Bool) × ((Fin L → Bool) × (Fin L → Bool)) :=
      { toFun := fun p => ((p.1 0, p.2 0), (fun i => p.1 i.succ, fun i => p.2 i.succ))
        invFun := fun q => (Fin.cons q.1.1 q.2.1, Fin.cons q.1.2 q.2.2)
        left_inv := fun p => by
          ext i <;> cases i using Fin.cases <;> rfl
        right_inv := fun q => by
          rcases q with ⟨⟨x0, y0⟩, ⟨xt, yt⟩⟩
          rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hstep : ∀ (xy0 : Bool × Bool),
        ∑ rest : (Fin L → Bool) × (Fin L → Bool),
          condChainProb M (L + 1) s1 (e.symm (xy0, rest)).1 (e.symm (xy0, rest)).2 =
        M.bitProb s1 xy0.1 * isingStep (lastBit hμ s1) xy0.1 xy0.2 := by
      rintro ⟨x0, y0⟩
      simp_rw [e, Equiv.coe_fn_symm_mk, condChainProb_succ, ← Finset.mul_sum, ih, mul_one]
    simp_rw [hstep]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, isingStep_sum_one, mul_one, M.bitProb_sum_one]

/-- Joint distribution of `(S_1, X_2^{L+1}, Y_2^{L+1})` for stationary Markov input `M`. -/
noncomputable def chainDist {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ) (L : ℕ) :
    ProbDist ((Fin μ → Bool) × (Fin L → Bool) × (Fin L → Bool)) where
  pmf := fun p => M.stat.pmf p.1 * condChainProb M L p.1 p.2.1 p.2.2
  nonneg := fun p => mul_nonneg (M.stat.nonneg p.1) (condChainProb_nonneg M L p.1 p.2.1 p.2.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, condChainProb_sum_one, mul_one, M.stat.sum_one]

/-- Joint distribution of `(S_1, Y_2^{k+1})` used in Lemma 2. -/
noncomputable def birchWindowDist {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ) (k : ℕ) :
    ProbDist ((Fin μ → Bool) × (Fin k → Bool)) :=
  (chainDist M k).map fun p => (p.1, p.2.2)

/-- Conditional entropy `H(Y_{k+1} | Y_2^k, S_1)` in bits (Lemma 2, for `k ≥ 1`). -/
noncomputable def birchCondEntropy {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  condEntropy ((birchWindowDist M k).map fun p =>
    (p.2 ⟨k - 1, by omega⟩, (p.1, fun i : Fin (k - 1) => p.2 ⟨i.val, by omega⟩)))

/-! ## Reindexing and Stationarity of `chainDist` -/

lemma ctxTraj_cast {μ L1 L2 : ℕ} (h : L1 = L2) (s1 : Fin μ → Bool) (x : Fin L1 → Bool)
    (t : Fin (L1 + 1)) :
    ctxTraj s1 (fun i : Fin L2 => x (i.cast h.symm)) (t.cast (congrArg (· + 1) h)) =
      ctxTraj s1 x t := by
  subst h; rfl

lemma condChainProb_cast {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    {L1 L2 : ℕ} (h : L1 = L2) (s1 : Fin μ → Bool) (x y : Fin L1 → Bool) :
    condChainProb M L2 s1 (fun i => x (i.cast h.symm)) (fun i => y (i.cast h.symm)) =
      condChainProb M L1 s1 x y := by
  subst h; rfl

lemma chainDist_cast_map {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    {L1 L2 : ℕ} (h : L1 = L2) :
    (chainDist M L1).map (fun p => (p.1, (fun i : Fin L2 => p.2.1 (i.cast h.symm),
      fun i : Fin L2 => p.2.2 (i.cast h.symm)))) = chainDist M L2 := by
  subst h
  exact probDist_map_id (chainDist M L1)

/-- One-step shift invariance: the distribution of `(S_2, X_3^{L+2}, Y_3^{L+2})` under
    `chainDist M (L + 1)` equals `chainDist M L`. -/
lemma chainDist_shift {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ) (L : ℕ) :
    (chainDist M (L + 1)).map
        (fun p => (nextContext p.1 (p.2.1 0), (fun i : Fin L => p.2.1 i.succ,
          fun i : Fin L => p.2.2 i.succ))) =
      chainDist M L := by
  apply probDist_eq'
  rintro ⟨s2, xt, yt⟩
  simp only [ProbDist.map]
  let e : ((Fin μ → Bool) × (Fin (L + 1) → Bool) × (Fin (L + 1) → Bool)) ≃
      ((Fin μ → Bool) × Bool × Bool) × ((Fin L → Bool) × (Fin L → Bool)) :=
    { toFun := fun p => ((p.1, p.2.1 0, p.2.2 0), (fun i => p.2.1 i.succ, fun i => p.2.2 i.succ))
      invFun := fun q => (q.1.1, Fin.cons q.1.2.1 q.2.1, Fin.cons q.1.2.2 q.2.2)
      left_inv := fun p => by
        rcases p with ⟨s1, x, y⟩
        ext i <;> first | rfl | (cases i using Fin.cases <;> rfl)
      right_inv := fun q => by
        rcases q with ⟨⟨s1, x0, y0⟩, ⟨x', y'⟩⟩
        rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner : ∀ (a : (Fin μ → Bool) × Bool × Bool),
      ∑ rest : (Fin L → Bool) × (Fin L → Bool),
        (if (nextContext a.1 a.2.1, rest) = (s2, (xt, yt)) then
          (chainDist M (L + 1)).pmf (e.symm (a, rest)) else 0) =
      if nextContext a.1 a.2.1 = s2 then
        M.stat.pmf a.1 * M.bitProb a.1 a.2.1 * isingStep (lastBit hμ a.1) a.2.1 a.2.2 *
          condChainProb M L s2 xt yt
      else 0 := by
    rintro ⟨s1, x0, y0⟩
    rw [Finset.sum_eq_single (xt, yt)]
    · by_cases hs : nextContext s1 x0 = s2
      · simp only [hs, ↓reduceIte, e, Equiv.coe_fn_symm_mk, chainDist, condChainProb_succ]
        ring
      · simp [hs]
    · intro rest _ hne
      rw [if_neg]
      intro h; exact hne (congr_arg Prod.snd h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have heq_f : ∀ (a : (Fin μ → Bool) × Bool × Bool) (rest : (Fin L → Bool) × (Fin L → Bool)),
      (nextContext (e.symm (a, rest)).1 ((e.symm (a, rest)).2.1 0),
        (fun i : Fin L => (e.symm (a, rest)).2.1 i.succ,
         fun i : Fin L => (e.symm (a, rest)).2.2 i.succ)) =
      (nextContext a.1 a.2.1, rest) := by
    rintro ⟨s1, x0, y0⟩ ⟨x', y'⟩; rfl
  simp_rw [heq_f, hinner]
  rw [Fintype.sum_prod_type]
  have hsum_y : ∀ s1 : Fin μ → Bool,
      ∑ p : Bool × Bool,
        (if nextContext s1 p.1 = s2 then
          M.stat.pmf s1 * M.bitProb s1 p.1 * isingStep (lastBit hμ s1) p.1 p.2 *
            condChainProb M L s2 xt yt
        else 0) =
      (∑ b : Bool, if nextContext s1 b = s2 then M.stat.pmf s1 * M.bitProb s1 b else 0) *
        condChainProb M L s2 xt yt := by
    intro s1
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hs : nextContext s1 b = s2
    · simp only [hs, ↓reduceIte]
      have hfactor : ∀ y0 : Bool,
          M.stat.pmf s1 * M.bitProb s1 b * isingStep (lastBit hμ s1) b y0 *
            condChainProb M L s2 xt yt =
          (M.stat.pmf s1 * M.bitProb s1 b * condChainProb M L s2 xt yt) *
            isingStep (lastBit hμ s1) b y0 := fun y0 => by ring
      simp_rw [hfactor, ← Finset.mul_sum, isingStep_sum_one, mul_one]
    · simp [hs]
  simp_rw [hsum_y, ← Finset.sum_mul]
  have hstat := M.stationary s2
  unfold StationaryMarkovInput.bitProb
  rw [hstat]
  rfl

/-- Iterated shift invariance: shifting `chainDist M (a + b)` by `a` steps yields `chainDist M b`. -/
lemma chainDist_shift_add {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ) (a b : ℕ) :
    (chainDist M (a + b)).map
        (fun p => (ctxTraj p.1 p.2.1 ⟨a, by omega⟩,
          (fun i : Fin b => p.2.1 ⟨a + i.val, by omega⟩,
           fun i : Fin b => p.2.2 ⟨a + i.val, by omega⟩))) =
      chainDist M b := by
  induction a with
  | zero =>
    have h0 := chainDist_cast_map M (zero_add b)
    convert h0 using 2
    funext p
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      (dsimp only; exact congrArg _ (Fin.ext (by simp only [Fin.val_cast]; omega)))
  | succ a ih =>
    have hcast : (a + 1) + b = (a + b) + 1 := by omega
    rw [← ih, ← chainDist_shift M (a + b), ← chainDist_cast_map M hcast]
    rw [probDist_map_comp, probDist_map_comp]
    congr 1; funext p
    simp only [Function.comp_apply]
    have hctx : ∀ k : Fin (a + b + 1),
        ctxTraj (nextContext p.1 (p.2.1 (Fin.cast hcast.symm 0)))
          (fun i : Fin (a + b) => p.2.1 (Fin.cast hcast.symm i.succ)) k =
          ctxTraj p.1 p.2.1 ⟨k.val + 1, by omega⟩ := by
      intro k
      induction k using Fin.induction with
      | zero =>
        have h1 : (⟨(0 : Fin (a + b + 1)).val + 1, by omega⟩ : Fin ((a + 1) + b + 1)) =
            (⟨0, by omega⟩ : Fin ((a + 1) + b)).succ := Fin.ext rfl
        rw [h1, ctxTraj_succ]; rfl
      | succ j ihj =>
        have hs : (⟨j.succ.val + 1, by omega⟩ : Fin ((a + 1) + b + 1)) =
            (⟨j.val + 1, by omega⟩ : Fin ((a + 1) + b)).succ := Fin.ext rfl
        rw [hs, ctxTraj_succ, ctxTraj_succ, ihj]
        rfl
    have hctx_a := hctx ⟨a, by omega⟩
    rw [hctx_a]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      (dsimp only; exact congrArg _ (Fin.ext (by simp only [Fin.val_cast, Fin.val_succ]; omega)))

/-- Factorization of `condChainProb` at split point `a`: `L = a + b`. -/
lemma condChainProb_add {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    (a b : ℕ) (s1 : Fin μ → Bool) (x y : Fin (a + b) → Bool) :
    condChainProb M (a + b) s1 x y =
      condChainProb M a s1 (fun i => x ⟨i.val, by omega⟩) (fun i => y ⟨i.val, by omega⟩) *
      condChainProb M b (ctxTraj s1 x ⟨a, by omega⟩)
        (fun i => x ⟨a + i.val, by omega⟩) (fun i => y ⟨a + i.val, by omega⟩) := by
  induction a generalizing s1 with
  | zero =>
    have hzero : condChainProb M 0 s1 (fun i => x ⟨i.val, by omega⟩) (fun i => y ⟨i.val, by omega⟩) = 1 := by
      simp [condChainProb]
    rw [hzero, one_mul, show (⟨0, by omega⟩ : Fin (0 + b + 1)) = 0 from rfl, ctxTraj_zero]
    rw [← condChainProb_cast M (zero_add b) s1 x y]
    congr 1 <;> (ext i; congr 1; exact Fin.ext (by simp))
  | succ a ih =>
    have hcast : (a + 1) + b = (a + b) + 1 := by omega
    let xHead : Bool := x ⟨0, by omega⟩
    let yHead : Bool := y ⟨0, by omega⟩
    let xTail : Fin (a + b) → Bool := fun i => x ⟨i.val + 1, by omega⟩
    let yTail : Fin (a + b) → Bool := fun i => y ⟨i.val + 1, by omega⟩
    have h1 : condChainProb M ((a + 1) + b) s1 x y =
        condChainProb M ((a + b) + 1) s1 (Fin.cons xHead xTail) (Fin.cons yHead yTail) := by
      rw [← condChainProb_cast M hcast s1 x y]
      congr 1 <;> (ext i; cases i using Fin.cases <;> rfl)
    have hpre_x : (fun i : Fin (a + 1) => x ⟨i.val, by omega⟩) =
        Fin.cons xHead (fun i : Fin a => xTail ⟨i.val, by omega⟩) := by
      ext i; cases i using Fin.cases <;> rfl
    have hpre_y : (fun i : Fin (a + 1) => y ⟨i.val, by omega⟩) =
        Fin.cons yHead (fun i : Fin a => yTail ⟨i.val, by omega⟩) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [h1, condChainProb_succ, hpre_x, hpre_y, condChainProb_succ,
      ih (nextContext s1 xHead) xTail yTail, ← mul_assoc]
    congr 1
    have hctx : ∀ k : Fin (a + b + 1),
        ctxTraj (nextContext s1 xHead) xTail k = ctxTraj s1 x ⟨k.val + 1, by omega⟩ := by
      intro k
      induction k using Fin.induction with
      | zero =>
        have h0 : (⟨(0 : Fin (a + b + 1)).val + 1, by omega⟩ : Fin ((a + 1) + b + 1)) =
            (⟨0, by omega⟩ : Fin ((a + 1) + b)).succ := Fin.ext rfl
        rw [h0, ctxTraj_succ]; rfl
      | succ j ihj =>
        have hs : (⟨j.succ.val + 1, by omega⟩ : Fin ((a + 1) + b + 1)) =
            (⟨j.val + 1, by omega⟩ : Fin ((a + 1) + b)).succ := Fin.ext rfl
        rw [hs, ctxTraj_succ, ctxTraj_succ, ihj]; rfl
    have hctx_a := hctx ⟨a, by omega⟩
    rw [hctx_a]
    congr 1
    · ext i; dsimp only [xTail]; congr 1; exact Fin.ext (by dsimp; omega)
    · ext i; dsimp only [yTail]; congr 1; exact Fin.ext (by dsimp; omega)

/-! ## Conditional Independence & Chain Rule for Output Entropy -/

/-- Conditional entropy `H(Y_{a+b+1} | Y_2^{a+b}, S_{a+1})` equals `H(Y_{b+1} | Y_2^b, S_1)`
    for any `a ≥ 0`, `b ≥ 1`, because past outputs `Y_2^{a+1}` are conditionally independent
    of future outputs `Y_{a+2}^{a+b+1}` given the Markov state `S_{a+1}`. -/
lemma birch_markov_drop_past {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    (a b : ℕ) (hb : 1 ≤ b) :
    let P := (chainDist M (a + b)).map fun p =>
      (p.2.2 ⟨a + (b - 1), by omega⟩,
       ((fun i : Fin a => p.2.2 ⟨i.val, by omega⟩),
        (ctxTraj p.1 p.2.1 ⟨a, by omega⟩, fun i : Fin (b - 1) => p.2.2 ⟨a + i.val, by omega⟩)))
    condEntropy (P.map fun t => (t.1, (t.2.1, t.2.2))) = birchCondEntropy M b hb := by
  intro P
  let pastWeight (yp : Fin a → Bool) (sm : Fin μ → Bool) : ℝ :=
    ∑ s1 : Fin μ → Bool, ∑ xp : Fin a → Bool,
      if ctxTraj s1 xp ⟨a, by omega⟩ = sm then M.stat.pmf s1 * condChainProb M a s1 xp yp else 0
  let futureProb (sm : Fin μ → Bool) (ym : Fin (b - 1) → Bool) (yl : Bool) : ℝ :=
    ∑ xf : Fin b → Bool,
      condChainProb M b sm xf (fun i : Fin b => if h : i.val < b - 1 then ym ⟨i.val, h⟩ else yl)
  have hP_factor : ∀ (yl : Bool) (yp : Fin a → Bool) (sm : Fin μ → Bool) (ym : Fin (b - 1) → Bool),
      P.pmf (yl, yp, (sm, ym)) = pastWeight yp sm * futureProb sm ym yl := by
    intro yl yp sm ym
    simp only [P, ProbDist.map, chainDist]
    let eSplit : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) :=
      { toFun := fun v => (fun i => v ⟨i.val, by omega⟩, fun i => v ⟨a + i.val, by omega⟩)
        invFun := fun p i => if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
        left_inv := fun v => by
          ext i; by_cases h : i.val < a
          · simp [h]
          · simp [h]; congr 1; ext; dsimp; omega
        right_inv := fun p => by
          ext i
          · simp [i.isLt]
          · have hnot : ¬ (a + i.val < a) := by omega
            simp [hnot] }
    let eAll : ((Fin μ → Bool) × (Fin (a + b) → Bool) × (Fin (a + b) → Bool)) ≃
        ((Fin μ → Bool) × (Fin a → Bool) × (Fin a → Bool)) × ((Fin b → Bool) × (Fin b → Bool)) :=
      { toFun := fun q => ((q.1, (eSplit q.2.1).1, (eSplit q.2.2).1),
          ((eSplit q.2.1).2, (eSplit q.2.2).2))
        invFun := fun r => (r.1.1, eSplit.symm (r.1.2.1, r.2.1), eSplit.symm (r.1.2.2, r.2.2))
        left_inv := fun q => by
          rcases q with ⟨s1, x, y⟩
          simp [eSplit.symm_apply_apply]
        right_inv := fun r => by
          rcases r with ⟨⟨s1, xp, yp'⟩, ⟨xf, yf⟩⟩
          simp [eSplit.apply_symm_apply] }
    rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
    have hctx_pre : ∀ (s1 : Fin μ → Bool) (xp : Fin a → Bool) (xf : Fin b → Bool),
        ctxTraj s1 (eSplit.symm (xp, xf)) ⟨a, by omega⟩ = ctxTraj s1 xp ⟨a, by omega⟩ := by
      intro s1 xp xf
      have hgen : ∀ (k : ℕ) (hk : k ≤ a),
          ctxTraj s1 (eSplit.symm (xp, xf)) ⟨k, by omega⟩ = ctxTraj s1 xp ⟨k, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          have h1 : (⟨k + 1, by omega⟩ : Fin (a + b + 1)) = (⟨k, by omega⟩ : Fin (a + b)).succ :=
            Fin.ext rfl
          have h2 : (⟨k + 1, by omega⟩ : Fin (a + 1)) = (⟨k, by omega⟩ : Fin a).succ := Fin.ext rfl
          rw [h1, h2, ctxTraj_succ, ctxTraj_succ]
          have hc1 : (⟨k, by omega⟩ : Fin (a + b)).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
          have hc2 : (⟨k, by omega⟩ : Fin a).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
          rw [hc1, hc2, ihk (by omega)]
          congr 1
          simp [eSplit, show k < a by omega]
      exact hgen a le_rfl
    let yTarget : Fin b → Bool := fun i => if h : i.val < b - 1 then ym ⟨i.val, h⟩ else yl
    have hmatch : ∀ (s1 : Fin μ → Bool) (xp yp' : Fin a → Bool) (xf yf : Fin b → Bool),
        ((eSplit.symm (yp', yf) ⟨a + (b - 1), by omega⟩,
          ((fun i : Fin a => eSplit.symm (yp', yf) ⟨i.val, by omega⟩),
           (ctxTraj s1 (eSplit.symm (xp, xf)) ⟨a, by omega⟩,
            fun i : Fin (b - 1) => eSplit.symm (yp', yf) ⟨a + i.val, by omega⟩))) =
          (yl, (yp, (sm, ym)))) ↔
        (yp' = yp ∧ ctxTraj s1 xp ⟨a, by omega⟩ = sm ∧ yf = yTarget) := by
      intro s1 xp yp' xf yf
      rw [hctx_pre]
      have hnot1 : ¬ (a + (b - 1) < a) := by omega
      have h1 : eSplit.symm (yp', yf) ⟨a + (b - 1), by omega⟩ = yf ⟨b - 1, by omega⟩ := by
        simp only [eSplit, Equiv.coe_fn_symm_mk, hnot1, ↓reduceDIte, Nat.add_sub_cancel_left]
      have h2 : (fun i : Fin a => eSplit.symm (yp', yf) ⟨i.val, by omega⟩) = yp' := by
        ext i; simp only [eSplit, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
      have h3 : (fun i : Fin (b - 1) => eSplit.symm (yp', yf) ⟨a + i.val, by omega⟩) =
          fun i : Fin (b - 1) => yf ⟨i.val, by omega⟩ := by
        ext i; have hn : ¬ (a + i.val < a) := by omega
        simp only [eSplit, Equiv.coe_fn_symm_mk, hn, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [h1, h2, h3]
      constructor
      · intro h
        have hyl := congr_arg Prod.fst h
        have hyp := congr_arg (fun q => q.2.1) h
        have hsm := congr_arg (fun q => q.2.2.1) h
        have hym := congr_arg (fun q => q.2.2.2) h
        refine ⟨hyp, hsm, ?_⟩
        ext i
        by_cases hi : i.val < b - 1
        · have := congr_fun hym ⟨i.val, hi⟩
          simpa [yTarget, hi] using this
        · have hiLt : i.val < b := i.isLt
          have hi_eq : i = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq]; simp only [yTarget, show ¬ (b - 1 < b - 1) from Nat.lt_irrefl _, ↓reduceDIte]
          exact hyl
      · rintro ⟨rfl, hsm, rfl⟩
        simp only [hsm, Prod.mk.injEq, true_and]
        constructor
        · simp [yTarget]
        · ext i; simp [yTarget, i.isLt]
    have hterm : ∀ (r1 : (Fin μ → Bool) × (Fin a → Bool) × (Fin a → Bool))
        (r2 : (Fin b → Bool) × (Fin b → Bool)),
        (if ( (eAll.symm (r1, r2)).2.2 ⟨a + (b - 1), by omega⟩,
              ((fun i : Fin a => (eAll.symm (r1, r2)).2.2 ⟨i.val, by omega⟩),
               (ctxTraj (eAll.symm (r1, r2)).1 (eAll.symm (r1, r2)).2.1 ⟨a, by omega⟩,
                fun i : Fin (b - 1) => (eAll.symm (r1, r2)).2.2 ⟨a + i.val, by omega⟩))) =
            (yl, (yp, (sm, ym)))
         then M.stat.pmf (eAll.symm (r1, r2)).1 *
              condChainProb M (a + b) (eAll.symm (r1, r2)).1
                (eAll.symm (r1, r2)).2.1 (eAll.symm (r1, r2)).2.2
         else 0) =
        (if r1.2.2 = yp ∧ ctxTraj r1.1 r1.2.1 ⟨a, by omega⟩ = sm ∧ r2.2 = yTarget then
          (M.stat.pmf r1.1 * condChainProb M a r1.1 r1.2.1 yp) *
            condChainProb M b sm r2.1 yTarget
        else 0) := by
      rintro ⟨s1, xp, yp'⟩ ⟨xf, yf⟩
      simp only [eAll, Equiv.coe_fn_symm_mk]
      rw [if_congr (hmatch s1 xp yp' xf yf) rfl rfl]
      split_ifs with h
      · rcases h with ⟨rfl, hsm, rfl⟩
        rw [condChainProb_add, hctx_pre, hsm, mul_assoc]
        have hx1 : (fun i : Fin a => eSplit.symm (xp, xf) ⟨i.val, by omega⟩) = xp := by
          ext i; simp only [eSplit, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
        have hy1 : (fun i : Fin a => eSplit.symm (yp', yTarget) ⟨i.val, by omega⟩) = yp' := by
          ext i; simp only [eSplit, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
        have hx2 : (fun i : Fin b => eSplit.symm (xp, xf) ⟨a + i.val, by omega⟩) = xf := by
          ext i; have hn : ¬ (a + i.val < a) := by omega
          simp only [eSplit, Equiv.coe_fn_symm_mk, hn, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hy2 : (fun i : Fin b => eSplit.symm (yp', yTarget) ⟨a + i.val, by omega⟩) = yTarget := by
          ext i; have hn : ¬ (a + i.val < a) := by omega
          simp only [eSplit, Equiv.coe_fn_symm_mk, hn, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [hx1, hy1, hx2, hy2]
      · rfl
    trans ∑ r1 : (Fin μ → Bool) × (Fin a → Bool) × (Fin a → Bool),
        ∑ r2 : (Fin b → Bool) × (Fin b → Bool),
          (if r1.2.2 = yp ∧ ctxTraj r1.1 r1.2.1 ⟨a, by omega⟩ = sm ∧ r2.2 = yTarget then
            (M.stat.pmf r1.1 * condChainProb M a r1.1 r1.2.1 yp) *
              condChainProb M b sm r2.1 yTarget
          else 0)
    · exact Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => by convert hterm r1 r2
    have hsum_r2 : ∀ (r1 : (Fin μ → Bool) × (Fin a → Bool) × (Fin a → Bool)),
        ∑ r2 : (Fin b → Bool) × (Fin b → Bool),
          (if r1.2.2 = yp ∧ ctxTraj r1.1 r1.2.1 ⟨a, by omega⟩ = sm ∧ r2.2 = yTarget then
            (M.stat.pmf r1.1 * condChainProb M a r1.1 r1.2.1 yp) *
              condChainProb M b sm r2.1 yTarget
          else 0) =
        (if r1.2.2 = yp ∧ ctxTraj r1.1 r1.2.1 ⟨a, by omega⟩ = sm then
          M.stat.pmf r1.1 * condChainProb M a r1.1 r1.2.1 yp
        else 0) * futureProb sm ym yl := by
      intro r1
      by_cases h1 : r1.2.2 = yp ∧ ctxTraj r1.1 r1.2.1 ⟨a, by omega⟩ = sm
      · simp only [h1, true_and, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        have hinner : ∀ xf : Fin b → Bool,
            ∑ yf : Fin b → Bool,
              (if yf = yTarget then
                (M.stat.pmf r1.1 * condChainProb M a r1.1 r1.2.1 yp) *
                  condChainProb M b sm xf yTarget
              else 0) =
            (M.stat.pmf r1.1 * condChainProb M a r1.1 r1.2.1 yp) *
              condChainProb M b sm xf yTarget := by
          intro xf
          rw [Finset.sum_eq_single yTarget]
          · rw [if_pos rfl]
          · intro yf _ hne; rw [if_neg hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        trans ∑ xf : Fin b → Bool,
            (M.stat.pmf r1.1 * condChainProb M a r1.1 r1.2.1 yp) *
              condChainProb M b sm xf yTarget
        · exact Finset.sum_congr rfl fun xf _ => hinner xf
        · rw [← Finset.mul_sum]
      · rw [if_neg h1, zero_mul]
        apply Finset.sum_eq_zero; intro r2 _
        rw [if_neg (fun ⟨hA, hB, _⟩ => h1 ⟨hA, hB⟩)]
    simp_rw [hsum_r2, ← Finset.sum_mul]
    congr 1
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro s1 _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro xp _
    rw [Finset.sum_eq_single yp]
    · simp
    · intro yp' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcmi : condMutualInfo P = 0 := by
    rw [condMutualInfo_eq_zero_iff]
    apply probDist_eq'
    rintro ⟨yLast, yPast, sMid, yMid⟩
    have hP_xz : (P.map fun t => (t.1, t.2.2)).pmf (yLast, (sMid, yMid)) =
        (∑ yp : Fin a → Bool, pastWeight yp sMid) * futureProb sMid yMid yLast := by
      simp only [ProbDist.map]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single yLast]
      · rw [Fintype.sum_prod_type, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro yp _
        rw [Finset.sum_eq_single (sMid, yMid)]
        · simp [hP_factor]
        · intro z _ hz; rw [if_neg]; intro h; exact hz (congr_arg Prod.snd h)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro yl' _ hne
        apply Finset.sum_eq_zero; intro q _
        rw [if_neg]; intro h; exact hne (congr_arg Prod.fst h)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_yz : (P.map fun t => (t.2.1, t.2.2)).pmf (yPast, (sMid, yMid)) =
        pastWeight yPast sMid * (∑ yl : Bool, futureProb sMid yMid yl) := by
      simp only [ProbDist.map]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro yl _
      rw [Fintype.sum_prod_type, Finset.sum_eq_single yPast]
      · rw [Finset.sum_eq_single (sMid, yMid)]
        · simp [hP_factor]
        · intro z _ hz; rw [if_neg]; intro h; exact hz (congr_arg Prod.snd h)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro yp' _ hne
        apply Finset.sum_eq_zero; intro z _
        rw [if_neg]; intro h; exact hne (congr_arg Prod.fst h)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_z : (P.map fun t => t.2.2).pmf (sMid, yMid) =
        (∑ yp : Fin a → Bool, pastWeight yp sMid) * (∑ yl : Bool, futureProb sMid yMid yl) := by
      simp only [ProbDist.map]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro yl _
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro yp _
      rw [Finset.sum_eq_single (sMid, yMid)]
      · simp [hP_factor]
      · intro z _ hz; rw [if_neg hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [condIndepDist]
    rw [hP_factor, hP_xz, hP_yz, hP_z]
    by_cases h0 : (∑ yp : Fin a → Bool, pastWeight yp sMid) * (∑ yl : Bool, futureProb sMid yMid yl) = 0
    · rw [if_pos h0]
      rcases mul_eq_zero.mp h0 with hA | hB
      · have hpw_nn : ∀ yp, 0 ≤ pastWeight yp sMid := fun yp =>
          Finset.sum_nonneg fun s1 _ => Finset.sum_nonneg fun xp _ => by
            split_ifs; exact mul_nonneg (M.stat.nonneg _) (condChainProb_nonneg _ _ _ _ _); exact le_rfl
        have hzero : pastWeight yPast sMid = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun yp _ => hpw_nn yp).mp hA yPast (Finset.mem_univ _)
        rw [hzero, zero_mul]
      · have hfp_nn : ∀ yl, 0 ≤ futureProb sMid yMid yl := fun yl =>
          Finset.sum_nonneg fun xf _ => condChainProb_nonneg _ _ _ _ _
        have hzero : futureProb sMid yMid yLast = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun yl _ => hfp_nn yl).mp hB yLast (Finset.mem_univ _)
        rw [hzero, mul_zero]
    · rw [if_neg h0]
      have hA : ∑ yp : Fin a → Bool, pastWeight yp sMid ≠ 0 := left_ne_zero_of_mul h0
      have hB : ∑ yl : Bool, futureProb sMid yMid yl ≠ 0 := right_ne_zero_of_mul h0
      field_simp [hA, hB]
  -- From `condMutualInfo P = 0`, we get `H(X | Y, Z) = H(X | Z)`
  have hdrop : condEntropy (P.map fun t => (t.1, (t.2.1, t.2.2))) =
      condEntropy (P.map fun t => (t.1, t.2.2)) := by
    unfold condMutualInfo at hcmi
    unfold condEntropy
    have h1 : (P.map fun t => (t.1, (t.2.1, t.2.2))) = P := probDist_map_id P
    have h2 : P.snd = P.map fun t => (t.2.1, t.2.2) := probDist_snd_eq_map P
    have h3 : (P.map fun t => (t.1, t.2.2)).snd = P.map fun t => t.2.2 := by
      rw [probDist_snd_eq_map, probDist_map_comp]; rfl
    rw [h1, h2, h3]
    linarith
  rw [hdrop]
  congr 1
  unfold birchWindowDist
  rw [probDist_map_comp, probDist_map_comp, ← chainDist_shift_add M a b, probDist_map_comp]
  rfl

/-! ## Finite-Blocklength and Asymptotic Birch Lower Bound (Lemma 2) -/

/-- The `n`-bit marginal input distribution `(X_1, ..., X_n)` induced by `M` (`n ≥ 1`). -/
noncomputable def markovBlockInput {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    (n : ℕ) (hn : 1 ≤ n) : ProbDist (Fin n → Bool) :=
  (chainDist M (n - 1)).map fun p =>
    Fin.cons (lastBit hμ p.1) (fun i : Fin (n - 1) => p.2.1 i) ∘ finCongr (by omega : n = (n - 1) + 1)

/-- Expected flip indicator at step `0` under `chainDist M (m + 1)` equals `M.flipProb`. -/
private lemma chainDist_first_flip {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ) (m : ℕ) :
    ∑ q : (Fin μ → Bool) × (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool),
      (chainDist M (m + 1)).pmf q *
        (if lastBit hμ q.1 = q.2.1 0 then (0 : ℝ) else 1) = M.flipProb := by
  let e : ((Fin μ → Bool) × (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) ≃
      ((Fin μ → Bool) × Bool × Bool) × ((Fin m → Bool) × (Fin m → Bool)) :=
    { toFun := fun p => ((p.1, p.2.1 0, p.2.2 0), (fun i => p.2.1 i.succ, fun i => p.2.2 i.succ))
      invFun := fun q => (q.1.1, Fin.cons q.1.2.1 q.2.1, Fin.cons q.1.2.2 q.2.2)
      left_inv := fun p => by
        rcases p with ⟨s1, x, y⟩
        ext i <;> first | rfl | (cases i using Fin.cases <;> rfl)
      right_inv := fun q => by
        rcases q with ⟨⟨s1, x0, y0⟩, ⟨x', y'⟩⟩
        rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hstep_sum : ∀ (a : (Fin μ → Bool) × Bool × Bool),
      ∑ rest : (Fin m → Bool) × (Fin m → Bool),
        (chainDist M (m + 1)).pmf (e.symm (a, rest)) *
          (if lastBit hμ (e.symm (a, rest)).1 = (e.symm (a, rest)).2.1 0 then (0 : ℝ) else 1) =
      (M.stat.pmf a.1 * M.bitProb a.1 a.2.1 * (if lastBit hμ a.1 = a.2.1 then (0 : ℝ) else 1)) *
        isingStep (lastBit hμ a.1) a.2.1 a.2.2 := by
    rintro ⟨s1, x0, y0⟩
    have hterm : ∀ rest : (Fin m → Bool) × (Fin m → Bool),
        (chainDist M (m + 1)).pmf (e.symm ((s1, x0, y0), rest)) *
          (if lastBit hμ (e.symm ((s1, x0, y0), rest)).1 =
              (e.symm ((s1, x0, y0), rest)).2.1 0 then (0 : ℝ) else 1) =
        ((M.stat.pmf s1 * M.bitProb s1 x0 * (if lastBit hμ s1 = x0 then (0 : ℝ) else 1)) *
          isingStep (lastBit hμ s1) x0 y0) *
          condChainProb M m (nextContext s1 x0) rest.1 rest.2 := by
      rintro ⟨xt, yt⟩
      simp only [e, Equiv.coe_fn_symm_mk, chainDist, condChainProb_succ, Fin.cons_zero]
      ring
    simp_rw [hterm, ← Finset.mul_sum, condChainProb_sum_one, mul_one]
  simp_rw [hstep_sum]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro s1 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro b _
  dsimp only
  trans (M.stat.pmf s1 * M.bitProb s1 b * (if lastBit hμ s1 = b then (0 : ℝ) else 1)) *
    ∑ y : Bool, isingStep (lastBit hμ s1) b y
  · rw [Finset.mul_sum]
  · rw [isingStep_sum_one, mul_one]

/-- **Lemma 2 (finite-blocklength form):** For every `n ≥ k + 1` (`k ≥ 1`), the stationary
    order-`μ` Markov input `M` achieves
    `I(X₁ⁿ; Y₁ⁿ) ≥ (n - k) * H(Y_{k+1} | Y₂ᵏ, S₁) - (n - 1) * p_f`. -/
theorem ising_birch_lower_finite {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    (k n : ℕ) (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (x0 : Bool) :
    ((n - k : ℕ) : ℝ) * birchCondEntropy M k hk - ((n - 1 : ℕ) : ℝ) * M.flipProb ≤
      mutualInfo (isingJointDist x0 (markovBlockInput M n (by omega))) := by
  have hn : 1 ≤ n := by omega
  let P_in := markovBlockInput M n hn
  let J := isingJointDist x0 P_in
  let dropFirst : (Fin n → Bool) → (Fin (n - 1) → Bool) := fun y i => y ⟨i.val + 1, by omega⟩
  have hdrop1 : mutualInfo (J.map fun p => (p.1, dropFirst p.2)) ≤ mutualInfo J :=
    mutualInfo_map_right_le J dropFirst
  let packX : (Fin μ → Bool) × (Fin (n - 1) → Bool) × (Fin (n - 1) → Bool) →
      (Fin n → Bool) × (Fin (n - 1) → Bool) := fun p =>
    (Fin.cons (lastBit hμ p.1) p.2.1 ∘ finCongr (by omega : n = (n - 1) + 1), p.2.2)
  let J2 := J.map fun p => (p.1, dropFirst p.2)
  -- Helper: split `isingBlockProb x0 x y` into step 0 and tail `isingBlockProb (x 0) xTail yTail`
  have hising_split : ∀ (x : Fin n → Bool) (y0 : Bool) (yTail : Fin (n - 1) → Bool),
      isingBlockProb x0 x (fun i : Fin n => if h : i.val = 0 then y0 else yTail ⟨i.val - 1, by omega⟩) =
        isingStep x0 (x ⟨0, by omega⟩) y0 *
          isingBlockProb (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) yTail := by
    intro x y0 yTail
    unfold isingBlockProb
    let eIdx : Fin n ≃ Fin ((n - 1) + 1) := finCongr (by omega)
    rw [← Equiv.prod_comp eIdx.symm, Fin.prod_univ_succ]
    congr 1
    apply Finset.prod_congr rfl; intro i _
    have hne : i.val + 1 ≠ 0 := by omega
    simp only [eIdx, extInput, finCongr_symm, finCongr_apply, Fin.val_cast,
      Fin.val_succ, hne, ↓reduceDIte, Nat.add_sub_cancel]
    have hfirst : (Fin.cons x0 x : Fin (n + 1) → Bool) (Fin.cast (by omega : (n - 1) + 1 = n) i.succ).castSucc =
        (Fin.cons (x ⟨0, by omega⟩) (fun j : Fin (n - 1) => x ⟨j.val + 1, by omega⟩) : Fin ((n - 1) + 1) → Bool) i.castSucc := by
      by_cases hi : i.val = 0
      · have h1 : (Fin.cast (by omega : (n - 1) + 1 = n) i.succ).castSucc = (⟨0, by omega⟩ : Fin n).succ :=
          Fin.ext (by simp [hi])
        have h2 : i.castSucc = 0 := Fin.ext (by simp [hi])
        rw [h1, h2, Fin.cons_succ, Fin.cons_zero]
      · have h1 : (Fin.cast (by omega : (n - 1) + 1 = n) i.succ).castSucc = (⟨i.val, by omega⟩ : Fin n).succ :=
          Fin.ext (by simp)
        have h2 : i.castSucc = (⟨i.val - 1, by omega⟩ : Fin (n - 1)).succ := Fin.ext (by simp; omega)
        rw [h1, h2, Fin.cons_succ, Fin.cons_succ]
        congr 1; exact Fin.ext (by dsimp; omega)
    rw [hfirst]
    rfl
  -- Explicit formula for `J2.pmf (x, yTail)`
  have hJ2_pmf : ∀ x yTail, J2.pmf (x, yTail) =
      P_in.pmf x * isingBlockProb (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) yTail := by
    intro x yTail
    simp only [J2, J, isingJointDist, ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · let eY : (Fin n → Bool) ≃ Bool × (Fin (n - 1) → Bool) :=
        { toFun := fun y => (y ⟨0, by omega⟩, dropFirst y)
          invFun := fun q i => if h : i.val = 0 then q.1 else q.2 ⟨i.val - 1, by omega⟩
          left_inv := fun y => by
            ext i; by_cases h : i.val = 0
            · simp [h]; congr 1; exact Fin.ext h.symm
            · simp [h, dropFirst]; congr 1; ext; dsimp; omega
          right_inv := fun q => by
            ext i
            · simp
            · simp [dropFirst] }
      rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
      have hd : ∀ y0 yt', dropFirst (eY.symm (y0, yt')) = yt' := fun y0 yt' => by
        ext i; simp [eY, dropFirst]
      simp_rw [hd]
      have hinner : ∀ y0 : Bool,
          ∑ yt' : Fin (n - 1) → Bool,
            (if (x, yt') = (x, yTail) then P_in.pmf x * isingBlockProb x0 x (eY.symm (y0, yt')) else 0) =
          (P_in.pmf x * isingBlockProb (x ⟨0, by omega⟩)
            (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) yTail) *
          isingStep x0 (x ⟨0, by omega⟩) y0 := by
        intro y0
        rw [Finset.sum_eq_single yTail]
        · simp only [↓reduceIte]
          have hsp := hising_split x y0 yTail
          change P_in.pmf x * isingBlockProb x0 x (fun i : Fin n => if h : i.val = 0 then y0 else yTail ⟨i.val - 1, by omega⟩) = _
          rw [hsp]; ring
        · intro yt' _ hne; rw [if_neg]; intro h; exact hne (congr_arg Prod.snd h)
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, ← Finset.mul_sum, isingStep_sum_one, mul_one]
    · intro x' _ hne
      apply Finset.sum_eq_zero; intro y _
      rw [if_neg]; intro h; exact hne (congr_arg Prod.fst h)
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Identify `J2 = (chainDist M (n - 1)).map packX`
  have hlaw : J2 = (chainDist M (n - 1)).map packX := by
    apply probDist_eq'; rintro ⟨x, yTail⟩
    rw [hJ2_pmf]
    simp only [P_in, markovBlockInput, ProbDist.map, chainDist]
    have hsum_y_chain : ∀ (s1 : Fin μ → Bool) (x' : Fin (n - 1) → Bool),
        ∑ y' : Fin (n - 1) → Bool, condChainProb M (n - 1) s1 x' y' =
          ∏ t : Fin (n - 1), M.bitProb (ctxTraj s1 x' t.castSucc) (x' t) := by
      intro s1 x'
      unfold condChainProb
      rw [← Fintype.prod_sum (fun (t : Fin (n - 1)) (yt : Bool) =>
        M.bitProb (ctxTraj s1 x' t.castSucc) (x' t) *
          isingStep (lastBit hμ (ctxTraj s1 x' t.castSucc)) (x' t) yt)]
      apply Finset.prod_congr rfl; intro t _
      rw [← Finset.mul_sum, isingStep_sum_one, mul_one]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s1 _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x' _
    by_cases hx' : (Fin.cons (lastBit hμ s1) x' ∘ finCongr (by omega : n = (n - 1) + 1)) = x
    · simp only [hx', ↓reduceIte, packX]
      rw [← Finset.mul_sum, hsum_y_chain]
      rw [Finset.sum_eq_single yTail]
      · simp only [↓reduceIte, condChainProb, isingBlockProb, Finset.prod_mul_distrib, mul_assoc]
        congr 2
        apply Finset.prod_congr rfl; intro t _
        have h1 : extInput (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) t.castSucc =
            lastBit hμ (ctxTraj s1 x' t.castSucc) := by
          rw [← hx']
          by_cases ht : t.val = 0
          · have h0 : t.castSucc = 0 := Fin.ext (by simp [ht])
            rw [h0, ctxTraj_zero, extInput_zero]
            rfl
          · have hs : t.castSucc = (⟨t.val - 1, by omega⟩ : Fin (n - 1)).succ := Fin.ext (by simp; omega)
            rw [hs, extInput_succ, lastBit_ctxTraj_succ]
            have hidx : (finCongr (by omega : n = (n - 1) + 1) ⟨(t.val - 1) + 1, by omega⟩) =
                (⟨t.val - 1, by omega⟩ : Fin (n - 1)).succ := Fin.ext (by simp)
            simp only [Function.comp_apply, hidx, Fin.cons_succ]
        have h2 : extInput (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) t.succ =
            x' t := by
          rw [← hx', extInput_succ]
          have hidx : (finCongr (by omega : n = (n - 1) + 1) ⟨t.val + 1, by omega⟩) = t.succ :=
            Fin.ext (by simp)
          simp only [Function.comp_apply, hidx, Fin.cons_succ]
        rw [h1, h2]
      · intro y' _ hne; rw [if_neg]; intro h; exact hne (congr_arg Prod.snd h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hx', ↓reduceIte, Finset.sum_const_zero, zero_mul]
      symm
      apply Finset.sum_eq_zero; intro y' _
      rw [if_neg]; intro h; exact hx' (congr_arg Prod.fst h)
  -- Step 3: Compute `mutualInfo J2 = H(Y_2^n) - (n - 1) * M.flipProb`
  have hmi_eq : mutualInfo J2 = shannonEntropy J2.snd - ((n - 1 : ℕ) : ℝ) * M.flipProb := by
    have hHcond : shannonEntropy J2 - shannonEntropy J2.fst = ((n - 1 : ℕ) : ℝ) * M.flipProb := by
      have hJ2_fst : J2.fst = P_in := by
        apply probDist_eq'; intro x
        simp only [ProbDist.fst, hJ2_pmf, ← Finset.mul_sum, isingBlockProb_sum_one, mul_one]
      have hHjoint : shannonEntropy J2 =
          shannonEntropy P_in + ∑ x : Fin n → Bool, P_in.pmf x *
            shannonEntropy (isingCondDist (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩)) := by
        unfold shannonEntropy
        rw [Fintype.sum_prod_type]
        have hterm : ∀ x : Fin n → Bool,
            ∑ yTail : Fin (n - 1) → Bool, negPLogP (J2.pmf (x, yTail)) =
              negPLogP (P_in.pmf x) + P_in.pmf x *
                ∑ yTail : Fin (n - 1) → Bool,
                  negPLogP (isingBlockProb (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) yTail) := by
          intro x
          by_cases hPx : P_in.pmf x = 0
          · simp [hJ2_pmf, hPx, negPLogP]
          · have hPx_pos : 0 < P_in.pmf x := lt_of_le_of_ne (P_in.nonneg x) (Ne.symm hPx)
            have hsum_y : ∀ yTail : Fin (n - 1) → Bool,
                negPLogP (P_in.pmf x * isingBlockProb (x ⟨0, by omega⟩)
                  (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) yTail) =
                isingBlockProb (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) yTail *
                  negPLogP (P_in.pmf x) +
                P_in.pmf x * negPLogP (isingBlockProb (x ⟨0, by omega⟩)
                  (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) yTail) := by
              intro yTail
              by_cases hW : isingBlockProb (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) yTail = 0
              · simp [hW, negPLogP]
              · have hW_pos : 0 < isingBlockProb (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) yTail :=
                  lt_of_le_of_ne (isingBlockProb_nonneg _ _ _) (Ne.symm hW)
                have hmul_pos : 0 < P_in.pmf x * isingBlockProb (x ⟨0, by omega⟩)
                    (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) yTail := mul_pos hPx_pos hW_pos
                simp only [negPLogP, not_le.mpr hmul_pos, not_le.mpr hPx_pos, not_le.mpr hW_pos,
                  ↓reduceIte, log2]
                rw [Real.log_mul hPx_pos.ne' hW_pos.ne']; ring
            simp_rw [hJ2_pmf, hsum_y, Finset.sum_add_distrib, ← Finset.sum_mul,
              isingBlockProb_sum_one, one_mul, ← Finset.mul_sum]
        simp_rw [hterm, Finset.sum_add_distrib, isingCondDist]
      rw [hHjoint, hJ2_fst, add_sub_cancel_left]
      simp_rw [isingCondDist_entropy]
      have hflip_step : ∀ t : Fin (n - 1),
          ∑ x : Fin n → Bool, P_in.pmf x *
            (if extInput (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) t.castSucc =
                extInput (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) t.succ
             then (0 : ℝ) else 1) = M.flipProb := by
        intro t
        have hexp :
            ∑ x : Fin n → Bool, P_in.pmf x *
              (if extInput (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) t.castSucc =
                  extInput (x ⟨0, by omega⟩) (fun i : Fin (n - 1) => x ⟨i.val + 1, by omega⟩) t.succ
               then (0 : ℝ) else 1) =
            ∑ p : (Fin μ → Bool) × (Fin (n - 1) → Bool) × (Fin (n - 1) → Bool),
              (chainDist M (n - 1)).pmf p *
                (if lastBit hμ (ctxTraj p.1 p.2.1 t.castSucc) = p.2.1 t then (0 : ℝ) else 1) := by
          simp only [P_in, markovBlockInput, ProbDist.map]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          let xp : Fin n → Bool :=
            Fin.cons (lastBit hμ p.1) (fun i : Fin (n - 1) => p.2.1 i) ∘ finCongr (by omega : n = (n - 1) + 1)
          rw [Finset.sum_eq_single xp]
          · rw [if_pos rfl]
            congr 1
            have h1 : extInput (xp ⟨0, by omega⟩) (fun i : Fin (n - 1) => xp ⟨i.val + 1, by omega⟩) t.castSucc =
                lastBit hμ (ctxTraj p.1 p.2.1 t.castSucc) := by
              by_cases ht : t.val = 0
              · have h0 : t.castSucc = 0 := Fin.ext (by simp [ht])
                rw [h0, ctxTraj_zero, extInput_zero]; rfl
              · have hs : t.castSucc = (⟨t.val - 1, by omega⟩ : Fin (n - 1)).succ := Fin.ext (by simp; omega)
                rw [hs, extInput_succ, lastBit_ctxTraj_succ]
                have hidx : (finCongr (by omega : n = (n - 1) + 1) ⟨(t.val - 1) + 1, by omega⟩) =
                    (⟨t.val - 1, by omega⟩ : Fin (n - 1)).succ := Fin.ext (by simp)
                simp only [xp, Function.comp_apply, hidx, Fin.cons_succ]
            have h2 : extInput (xp ⟨0, by omega⟩) (fun i : Fin (n - 1) => xp ⟨i.val + 1, by omega⟩) t.succ =
                p.2.1 t := by
              rw [extInput_succ]
              have hidx : (finCongr (by omega : n = (n - 1) + 1) ⟨t.val + 1, by omega⟩) = t.succ :=
                Fin.ext (by simp)
              simp only [xp, Function.comp_apply, hidx, Fin.cons_succ]
            rw [h1, h2]
          · intro x _ hne; rw [if_neg (Ne.symm hne), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hexp]
        let m := n - 2 - t.val
        have hlen : n - 1 = t.val + (m + 1) := by omega
        -- Reindex `chainDist M (n - 1)` to `chainDist M (t.val + (m + 1))` and shift by `t.val`
        have hshift_exp :
            ∑ p : (Fin μ → Bool) × (Fin (n - 1) → Bool) × (Fin (n - 1) → Bool),
              (chainDist M (n - 1)).pmf p *
                (if lastBit hμ (ctxTraj p.1 p.2.1 t.castSucc) = p.2.1 t then (0 : ℝ) else 1) =
            ∑ q : (Fin μ → Bool) × (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool),
              (chainDist M (m + 1)).pmf q *
                (if lastBit hμ q.1 = q.2.1 0 then (0 : ℝ) else 1) := by
          rw [← chainDist_shift_add M t.val (m + 1), ← chainDist_cast_map M hlen, probDist_map_comp]
          simp only [ProbDist.map, Function.comp_apply]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          let q0 : (Fin μ → Bool) × (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) :=
            (ctxTraj p.1 (fun i : Fin (t.val + (m + 1)) => p.2.1 (i.cast hlen.symm)) ⟨t.val, by omega⟩,
              (fun i => p.2.1 ((⟨t.val + i.val, by omega⟩ : Fin (t.val + (m + 1))).cast hlen.symm),
               fun i => p.2.2 ((⟨t.val + i.val, by omega⟩ : Fin (t.val + (m + 1))).cast hlen.symm)))
          rw [Finset.sum_eq_single q0]
          · simp only [↓reduceIte, q0]
            have hct := ctxTraj_cast hlen p.1 p.2.1 t.castSucc
            have hidx : t.castSucc.cast (congrArg (· + 1) hlen) = ⟨t.val, by omega⟩ := Fin.ext rfl
            rw [hidx] at hct
            have hidx2 : (⟨t.val + (0 : Fin (m + 1)).val, by omega⟩ : Fin (t.val + (m + 1))).cast hlen.symm = t :=
              Fin.ext (by simp)
            simp only [hct, hidx2]
          · intro q _ hne; rw [if_neg (Ne.symm hne), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hshift_exp]
        exact chainDist_first_flip M m
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hflip_step]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold mutualInfo
    linarith
  -- Step 4: Chain rule lower bound on `H(Y_2^n)` via `birch_markov_drop_past`
  have hY_ent : ((n - k : ℕ) : ℝ) * birchCondEntropy M k hk ≤ shannonEntropy J2.snd := by
    have hJ2_snd : J2.snd = (chainDist M (n - 1)).map fun p => p.2.2 := by
      rw [hlaw, probDist_snd_eq_map, probDist_map_comp]; rfl
    rw [hJ2_snd]
    have hgen : ∀ d : ℕ,
        (d : ℝ) * birchCondEntropy M k hk ≤
          shannonEntropy ((chainDist M (d + (k - 1))).map fun p => p.2.2) := by
      intro d
      induction d with
      | zero =>
        simp only [Nat.cast_zero, zero_mul]
        exact shannonEntropy_nonneg _
      | succ d ih =>
        let L := d + (k - 1)
        let eLast : (Fin (L + 1) → Bool) ≃ Bool × (Fin L → Bool) :=
          { toFun := fun y => (y ⟨L, by omega⟩, fun i => y ⟨i.val, by omega⟩)
            invFun := fun q i => if h : i.val < L then q.2 ⟨i.val, h⟩ else q.1
            left_inv := fun y => by
              ext i; by_cases h : i.val < L
              · simp [h]
              · have hiLt : i.val < L + 1 := i.isLt
                have hi : i = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
                simp [hi]
            right_inv := fun q => by
              ext i
              · simp
              · simp [i.isLt] }
        have hL1 : (d + 1) + (k - 1) = L + 1 := by omega
        have hstep_ent :
            shannonEntropy ((chainDist M (L + 1)).map fun p => p.2.2) =
              shannonEntropy ((chainDist M L).map fun p => p.2.2) +
              condEntropy (((chainDist M (L + 1)).map fun p => p.2.2).map eLast) := by
          have hchain := shannonEntropy_chain_rule (((chainDist M (L + 1)).map fun p => p.2.2).map eLast)
          have heq1 : shannonEntropy (((chainDist M (L + 1)).map fun p => p.2.2).map eLast) =
              shannonEntropy ((chainDist M (L + 1)).map fun p => p.2.2) :=
            shannonEntropy_map_equiv eLast _
          have hsnd : (((chainDist M (L + 1)).map fun p => p.2.2).map eLast).snd =
              (chainDist M L).map fun p => p.2.2 := by
            rw [probDist_snd_eq_map, probDist_map_comp, probDist_map_comp]
            apply probDist_eq'; intro yPre
            simp only [ProbDist.map, Function.comp_apply, chainDist]
            let eX : (Fin (L + 1) → Bool) ≃ (Fin L → Bool) × Bool :=
              { toFun := fun v => (fun i => v ⟨i.val, by omega⟩, v ⟨L, by omega⟩)
                invFun := fun q i => if h : i.val < L then q.1 ⟨i.val, h⟩ else q.2
                left_inv := fun v => by
                  ext i; by_cases h : i.val < L
                  · simp [h]
                  · have hiLt : i.val < L + 1 := i.isLt
                    have hi : i = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
                    simp [hi]
                right_inv := fun q => by
                  ext i
                  · simp [i.isLt]
                  · simp }
            let eAll : ((Fin μ → Bool) × (Fin (L + 1) → Bool) × (Fin (L + 1) → Bool)) ≃
                ((Fin μ → Bool) × (Fin L → Bool) × (Fin L → Bool)) × (Bool × Bool) :=
              { toFun := fun p => ((p.1, (eX p.2.1).1, (eX p.2.2).1), ((eX p.2.1).2, (eX p.2.2).2))
                invFun := fun q => (q.1.1, eX.symm (q.1.2.1, q.2.1), eX.symm (q.1.2.2, q.2.2))
                left_inv := fun p => by rcases p with ⟨s1, x, y⟩; simp [eX.symm_apply_apply]
                right_inv := fun q => by rcases q with ⟨⟨s1, xp, yp⟩, ⟨xl, yl⟩⟩; simp [eX.apply_symm_apply] }
            rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; rintro ⟨s1, xp, yp⟩ _
            have hproj : ∀ xl yl : Bool,
                (eLast (eAll.symm ((s1, xp, yp), (xl, yl))).2.2).2 = yp := fun xl yl => by
              ext i; simp only [eLast, eAll, eX, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
            by_cases hyp : yp = yPre
            · subst hyp
              simp only [↓reduceIte]
              rw [Fintype.sum_prod_type]
              have hterm : ∀ xl yl : Bool,
                  (if (eLast (eAll.symm ((s1, xp, yp), (xl, yl))).2.2).2 = yp then
                    M.stat.pmf (eAll.symm ((s1, xp, yp), (xl, yl))).1 *
                      condChainProb M (L + 1) (eAll.symm ((s1, xp, yp), (xl, yl))).1
                        (eAll.symm ((s1, xp, yp), (xl, yl))).2.1 (eAll.symm ((s1, xp, yp), (xl, yl))).2.2
                  else 0) =
                  (M.stat.pmf s1 * condChainProb M L s1 xp yp) *
                    (M.bitProb (ctxTraj s1 xp ⟨L, by omega⟩) xl *
                     isingStep (lastBit hμ (ctxTraj s1 xp ⟨L, by omega⟩)) xl yl) := by
                intro xl yl
                rw [hproj xl yl, if_pos rfl]
                simp only [eAll, Equiv.coe_fn_symm_mk]
                have hadd := condChainProb_add M L 1 s1 (eX.symm (xp, xl)) (eX.symm (yp, yl))
                have hx1 : (fun i : Fin L => eX.symm (xp, xl) ⟨i.val, by omega⟩) = xp := by
                  ext i; simp only [eX, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
                have hy1 : (fun i : Fin L => eX.symm (yp, yl) ⟨i.val, by omega⟩) = yp := by
                  ext i; simp only [eX, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
                have hctxL : ctxTraj s1 (eX.symm (xp, xl)) ⟨L, by omega⟩ =
                    ctxTraj s1 xp ⟨L, by omega⟩ := by
                  have hgen' : ∀ (j : ℕ) (hj : j ≤ L),
                      ctxTraj s1 (eX.symm (xp, xl)) ⟨j, by omega⟩ = ctxTraj s1 xp ⟨j, by omega⟩ := by
                    intro j; induction j with
                    | zero => intro _; rfl
                    | succ j ihj =>
                      intro hj
                      have h1 : (⟨j + 1, by omega⟩ : Fin (L + 1 + 1)) = (⟨j, by omega⟩ : Fin (L + 1)).succ := Fin.ext rfl
                      have h2 : (⟨j + 1, by omega⟩ : Fin (L + 1)) = (⟨j, by omega⟩ : Fin L).succ := Fin.ext rfl
                      rw [h1, h2, ctxTraj_succ, ctxTraj_succ]
                      have hc1 : (⟨j, by omega⟩ : Fin (L + 1)).castSucc = ⟨j, by omega⟩ := Fin.ext rfl
                      have hc2 : (⟨j, by omega⟩ : Fin L).castSucc = ⟨j, by omega⟩ := Fin.ext rfl
                      rw [hc1, hc2, ihj (by omega)]
                      congr 1; simp only [eX, Equiv.coe_fn_symm_mk, show j < L by omega, ↓reduceDIte]
                  exact hgen' L le_rfl
                rw [hadd, hx1, hy1, hctxL]
                have h1 : condChainProb M 1 (ctxTraj s1 xp ⟨L, by omega⟩)
                    (fun i : Fin 1 => eX.symm (xp, xl) ⟨L + i.val, by omega⟩)
                    (fun i : Fin 1 => eX.symm (yp, yl) ⟨L + i.val, by omega⟩) =
                    M.bitProb (ctxTraj s1 xp ⟨L, by omega⟩) xl *
                      isingStep (lastBit hμ (ctxTraj s1 xp ⟨L, by omega⟩)) xl yl := by
                  unfold condChainProb
                  rw [Fin.prod_univ_one]
                  have hnot : ¬ (L + (0 : Fin 1).val < L) := by simp
                  simp only [eX, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte, Fin.castSucc_zero, ctxTraj_zero]
                rw [h1]; ring
              trans (M.stat.pmf s1 * condChainProb M L s1 xp yp) *
                  (∑ xl : Bool, ∑ yl : Bool,
                    M.bitProb (ctxTraj s1 xp ⟨L, by omega⟩) xl *
                      isingStep (lastBit hμ (ctxTraj s1 xp ⟨L, by omega⟩)) xl yl)
              · rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro xl _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro yl _
                convert hterm xl yl
              have hone : ∑ xl : Bool, ∑ yl : Bool,
                  M.bitProb (ctxTraj s1 xp ⟨L, by omega⟩) xl *
                    isingStep (lastBit hμ (ctxTraj s1 xp ⟨L, by omega⟩)) xl yl = 1 := by
                have hinner : ∀ xl : Bool,
                    ∑ yl : Bool, M.bitProb (ctxTraj s1 xp ⟨L, by omega⟩) xl *
                      isingStep (lastBit hμ (ctxTraj s1 xp ⟨L, by omega⟩)) xl yl =
                    M.bitProb (ctxTraj s1 xp ⟨L, by omega⟩) xl := fun xl => by
                  trans M.bitProb (ctxTraj s1 xp ⟨L, by omega⟩) xl *
                    ∑ yl : Bool, isingStep (lastBit hμ (ctxTraj s1 xp ⟨L, by omega⟩)) xl yl
                  · rw [Finset.mul_sum]
                  · rw [isingStep_sum_one, mul_one]
                trans ∑ xl : Bool, M.bitProb (ctxTraj s1 xp ⟨L, by omega⟩) xl
                · exact Finset.sum_congr rfl fun xl _ => hinner xl
                · exact M.bitProb_sum_one _
              rw [hone, mul_one]
            · simp only [hyp, ↓reduceIte]
              apply Finset.sum_eq_zero; rintro ⟨xl, yl⟩ _
              simp only [hproj xl yl, hyp, ↓reduceIte]
          unfold condEntropy at *
          rw [heq1, hsnd] at *
          linarith
        have hcond_ge : birchCondEntropy M k hk ≤
            condEntropy (((chainDist M (L + 1)).map fun p => p.2.2).map eLast) := by
          have hL1_eq : L + 1 = d + k := by omega
          have hmarkov := birch_markov_drop_past M d k hk
          let Q3 := (chainDist M (d + k)).map fun p =>
            (p.2.2 ⟨d + (k - 1), by omega⟩,
             (ctxTraj p.1 p.2.1 ⟨d, by omega⟩,
              fun i : Fin (d + (k - 1)) => p.2.2 ⟨i.val, by omega⟩))
          have hnonneg : 0 ≤ condMutualInfo Q3 := condMutualInfo_nonneg Q3
          have hbi : condEntropy Q3 = birchCondEntropy M k hk := by
            rw [← hmarkov]
            let eCond : ((Fin μ → Bool) × (Fin (d + (k - 1)) → Bool)) ≃
                ((Fin d → Bool) × ((Fin μ → Bool) × (Fin (k - 1) → Bool))) :=
              { toFun := fun q => (fun i => q.2 ⟨i.val, by omega⟩,
                  (q.1, fun i => q.2 ⟨d + i.val, by omega⟩))
                invFun := fun r => (r.2.1, fun i =>
                  if h : i.val < d then r.1 ⟨i.val, h⟩ else r.2.2 ⟨i.val - d, by omega⟩)
                left_inv := fun q => by
                  rcases q with ⟨s, y⟩; ext i
                  · rfl
                  · by_cases h : i.val < d
                    · simp [h]
                    · simp [h]; congr 1; ext; dsimp; omega
                right_inv := fun r => by
                  rcases r with ⟨y1, s, y2⟩
                  refine Prod.ext (by ext i; simp [i.isLt]) (Prod.ext rfl (by
                    ext i; dsimp only; have hn : ¬ (d + i.val < d) := by omega
                    simp only [hn, ↓reduceDIte, Nat.add_sub_cancel_left])) }
            unfold condEntropy
            have h1 : shannonEntropy Q3 =
                shannonEntropy (((chainDist M (d + k)).map fun p =>
                  (p.2.2 ⟨d + (k - 1), by omega⟩,
                   ((fun i : Fin d => p.2.2 ⟨i.val, by omega⟩),
                    (ctxTraj p.1 p.2.1 ⟨d, by omega⟩,
                     fun i : Fin (k - 1) => p.2.2 ⟨d + i.val, by omega⟩)))).map fun t => (t.1, (t.2.1, t.2.2))) := by
              rw [← shannonEntropy_map_equiv (Equiv.prodCongr (Equiv.refl Bool) eCond) Q3]
              congr 1
              simp only [Q3]
              rw [probDist_map_comp, probDist_map_comp]; rfl
            have h2 : shannonEntropy Q3.snd =
                shannonEntropy ((((chainDist M (d + k)).map fun p =>
                  (p.2.2 ⟨d + (k - 1), by omega⟩,
                   ((fun i : Fin d => p.2.2 ⟨i.val, by omega⟩),
                    (ctxTraj p.1 p.2.1 ⟨d, by omega⟩,
                     fun i : Fin (k - 1) => p.2.2 ⟨d + i.val, by omega⟩)))).map fun t => (t.1, (t.2.1, t.2.2))).snd) := by
              rw [← shannonEntropy_map_equiv eCond Q3.snd]
              congr 1
              simp only [Q3]
              rw [probDist_snd_eq_map, probDist_snd_eq_map, probDist_map_comp, probDist_map_comp,
                probDist_map_comp, probDist_map_comp]
              rfl
            rw [h1, h2]
          have hcond_le : condEntropy Q3 ≤ condEntropy (Q3.map fun t => (t.1, t.2.2)) := by
            unfold condMutualInfo at hnonneg
            unfold condEntropy
            have h2 : Q3.snd = Q3.map fun t => (t.2.1, t.2.2) := probDist_snd_eq_map Q3
            have h3 : (Q3.map fun t => (t.1, t.2.2)).snd = Q3.map fun t => t.2.2 := by
              rw [probDist_snd_eq_map, probDist_map_comp]; rfl
            rw [h2, h3]
            linarith
          have hQ3_eq : Q3.map (fun t => (t.1, t.2.2)) =
              ((chainDist M (L + 1)).map fun p => p.2.2).map eLast := by
            simp only [Q3]
            rw [← chainDist_cast_map M hL1_eq, probDist_map_comp, probDist_map_comp, probDist_map_comp]
            rfl
          rw [← hQ3_eq, ← hbi]
          exact hcond_le
        rw [hL1, hstep_ent]
        push_cast
        linarith
    have hspec := hgen (n - k)
    have hlen : n - k + (k - 1) = n - 1 := by omega
    rw [hlen] at hspec
    exact hspec
  linarith

/-- **Lemma 2 (asymptotic statement):** For every stationary order-`μ` Markov input `M` (`μ ≥ 1`)
    and every `k ≥ 1`, `H(Y_{k+1} | Y₂ᵏ, S₁) - p_f ≤ C_Ising` (proved for the `liminf` capacity). -/
theorem lemma2_birch_lower_bound {μ : ℕ} {hμ : 1 ≤ μ} (M : StationaryMarkovInput μ hμ)
    (k : ℕ) (hk : 1 ≤ k) (x0 : Bool) :
    birchCondEntropy M k hk - M.flipProb ≤ isingCapacityLower x0 := by
  unfold isingCapacityLower
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => isingBlockMaxMI x0 n / (n : ℝ)) := by
    refine ⟨1, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    show isingBlockMaxMI x0 n / (n : ℝ) ≤ 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_one hn_pos]
    exact isingBlockMaxMI_le x0 n
  have hbound : ∀ᶠ n : ℕ in atTop,
      (((n - k : ℕ) : ℝ) / (n : ℝ)) * birchCondEntropy M k hk -
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * M.flipProb ≤
      isingBlockMaxMI x0 n / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfin := ising_birch_lower_finite M k n hk hn x0
    have hmax : mutualInfo (isingJointDist x0 (markovBlockInput M n (by omega))) ≤
        isingBlockMaxMI x0 n :=
      le_csSup (isingBlockMaxMI_bddAbove x0 n) ⟨markovBlockInput M n (by omega), rfl⟩
    have hle : ((n - k : ℕ) : ℝ) * birchCondEntropy M k hk - ((n - 1 : ℕ) : ℝ) * M.flipProb ≤
        isingBlockMaxMI x0 n := le_trans hfin hmax
    rw [le_div_iff₀ hn_pos]
    calc ((((n - k : ℕ) : ℝ) / (n : ℝ)) * birchCondEntropy M k hk -
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * M.flipProb) * (n : ℝ)
        = ((n - k : ℕ) : ℝ) * birchCondEntropy M k hk - ((n - 1 : ℕ) : ℝ) * M.flipProb := by
          field_simp [hn_pos.ne']
      _ ≤ isingBlockMaxMI x0 n := hle
  have hlim_sub : ∀ c : ℕ, Tendsto (fun n : ℕ => ((n - c : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    intro c
    have hev : ∀ᶠ n : ℕ in atTop,
        ((n - c : ℕ) : ℝ) / (n : ℝ) = 1 - (c : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (max c 1)] with n hn
      have hcn : c ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := le_max_right c 1; omega)
      rw [Nat.cast_sub hcn, sub_div, div_self hn_pos.ne']
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlim : Tendsto (fun n : ℕ =>
        (((n - k : ℕ) : ℝ) / (n : ℝ)) * birchCondEntropy M k hk -
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * M.flipProb)
      atTop (𝓝 (birchCondEntropy M k hk - M.flipProb)) := by
    simpa using ((hlim_sub k).mul_const (birchCondEntropy M k hk)).sub
      ((hlim_sub 1).mul_const M.flipProb)
  calc birchCondEntropy M k hk - M.flipProb
      = liminf (fun n : ℕ =>
          (((n - k : ℕ) : ℝ) / (n : ℝ)) * birchCondEntropy M k hk -
            (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * M.flipProb) atTop := hlim.liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => isingBlockMaxMI x0 n / (n : ℝ)) atTop :=
        liminf_le_liminf hbound hlim.isBoundedUnder_ge hbdd.isCoboundedUnder_ge

end InfoTheory.PaperProofs.IsingChannelCapacityBracket
