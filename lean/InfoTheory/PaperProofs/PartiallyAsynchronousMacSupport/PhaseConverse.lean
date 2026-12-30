import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProbHelpers

/-!
# Lemma 2: Per-Delay Phase-Profile Outer Bound

Proves Lemma 2 (`lem:phase-converse`) of `main.tex`:
For any length-`n` code `(enc₁, enc₂, dec)` with `d < n`, `M₁, M₂ ≥ 1`, and error
`asyncMacBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ ≤ ε` at delay pair `(d₁, d₂) ≤ d`,
with `δ = (n + d₁ - d₂) % n` and phase marginals `p_k^{(j)}`:
  `(1 - ε) * (∑_{i ∈ S} log2 M_i) - 1 ≤ ∑_{j : Fin n} f_S(p₁^{(j)}, p₂^{(j + δ)})`
for all `S ∈ {s1, s2, s12}`.

Also proves the multi-block / informed infinite-window version (`lemma2_phase_converse_inf`)
for `multiBlockInformedAvgError`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Local Information-Theoretic Helpers (Memoryless Channels & Mixtures) -/

/-- Precomposition of a DMC with a deterministic encoder `enc : γ → α`. -/
def dmcPre {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (W : DMC α β) (enc : γ → α) : DMC γ β where
  trans := fun c y => W.trans (enc c) y
  nonneg := fun c y => W.nonneg (enc c) y
  sum_one := fun c => W.sum_one (enc c)

/-- Time-varying memoryless product channel `∏_{i : Fin n} V_i`. -/
def tvDMC {α β : Type*} [Fintype α] [Fintype β] {n : ℕ} (V : Fin n → DMC α β) :
    DMC (Fin n → α) (Fin n → β) where
  trans := fun x y => ∏ i : Fin n, (V i).trans (x i) (y i)
  nonneg := fun x y => Finset.prod_nonneg fun i _ => (V i).nonneg (x i) (y i)
  sum_one := fun x => by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (V i).sum_one (x i)

/-- Subadditivity of Shannon entropy for a finite tuple `Fin n → α`. -/
lemma shannonEntropy_fin_le_sum {α : Type*} [Fintype α] :
    ∀ (n : ℕ) (P : ProbDist (Fin n → α)),
      shannonEntropy P ≤ ∑ i : Fin n, shannonEntropy (P.map (fun x => x i))
  | 0, P => by
    have hcard : Fintype.card (Fin 0 → α) ≤ 1 := by simp
    rw [shannonEntropy_eq_zero_of_card_le_one P hcard]; simp
  | n + 1, P => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, g⟩ => by simp }
    have h1 : shannonEntropy P = shannonEntropy (P.map e) := (shannonEntropy_map_equiv e P).symm
    have h2 := shannonEntropy_subadd (P.map e)
    have hfst : (P.map e).fst = P.map (fun x => x 0) := by
      rw [← probDist_map_fst, map_comp_eq]; rfl
    have hsnd : (P.map e).snd = P.map (fun x (i : Fin n) => x i.succ) := by
      rw [← probDist_map_snd, map_comp_eq]; rfl
    have ih := shannonEntropy_fin_le_sum n (P.map (fun x (i : Fin n) => x i.succ))
    have hmap : ∀ i : Fin n,
        (P.map (fun x (j : Fin n) => x j.succ)).map (fun g => g i) = P.map (fun x => x i.succ) := by
      intro i; rw [map_comp_eq]; rfl
    simp_rw [hmap] at ih
    rw [← h1, hfst, hsnd] at h2
    rw [Fin.sum_univ_succ]
    linarith

/-- Additivity of Shannon entropy for an independent product distribution `piProdDist`. -/
lemma shannonEntropy_piProdDist {N : ℕ} {α : Type*} [Fintype α] :
    ∀ (P : Fin N → ProbDist α),
      shannonEntropy (piProdDist P) = ∑ i : Fin N, shannonEntropy (P i) := by
  induction N with
  | zero =>
    intro P
    have hcard : Fintype.card (Fin 0 → α) ≤ 1 := by simp
    rw [shannonEntropy_eq_zero_of_card_le_one _ hcard]; simp
  | succ N ih =>
    intro P
    let e : (Fin (N + 1) → α) ≃ α × (Fin N → α) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, g⟩ => by simp }
    have hmap : (piProdDist P).map e = (P 0).prod (piProdDist (fun i => P i.succ)) := by
      classical
      unfold ProbDist.map ProbDist.prod piProdDist
      congr; funext ⟨a, g⟩
      rw [Finset.sum_eq_single (Fin.cons a g)]
      · simp [e, Fin.prod_univ_succ]
      · intro f _ hne
        split_ifs with h
        · exfalso; apply hne
          have := congrArg e.symm h
          rw [e.symm_apply_apply] at this
          exact this
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← shannonEntropy_map_equiv e, hmap, shannonEntropy_prod, ih (fun i => P i.succ),
      Fin.sum_univ_succ]

/-- Row distribution `W(· | x)` of a DMC `W`. -/
def dmcRowDist {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (x : α) : ProbDist β where
  pmf := W.trans x
  nonneg := W.nonneg x
  sum_one := W.sum_one x

/-- Entropy of `W.joint P` decomposes as `H(P) + ∑ x, P(x) H(W(·|x))`. -/
lemma shannonEntropy_dmc_joint {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (P : ProbDist α) :
    shannonEntropy (W.joint P) =
      shannonEntropy P + ∑ x : α, P.pmf x * shannonEntropy (dmcRowDist W x) := by
  unfold shannonEntropy DMC.joint dmcRowDist
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : α,
      ∑ y : β, negPLogP (P.pmf x * W.trans x y) =
        negPLogP (P.pmf x) + P.pmf x * ∑ y : β, negPLogP (W.trans x y) := by
    intro x
    by_cases hpx : P.pmf x ≤ 0
    · have hpx0 : P.pmf x = 0 := le_antisymm hpx (P.nonneg x)
      simp [hpx0, negPLogP]
    · push_neg at hpx
      rw [Finset.mul_sum]
      have hsum : ∑ y : β, negPLogP (P.pmf x * W.trans x y) =
          ∑ y : β, (W.trans x y * negPLogP (P.pmf x) + P.pmf x * negPLogP (W.trans x y)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hwy : W.trans x y ≤ 0
        · have hwy0 : W.trans x y = 0 := le_antisymm hwy (W.nonneg x y)
          simp [hwy0, negPLogP]
        · push_neg at hwy
          have hmul : 0 < P.pmf x * W.trans x y := mul_pos hpx hwy
          simp only [negPLogP, not_le.mpr hmul, not_le.mpr hpx, not_le.mpr hwy, ↓reduceIte]
          rw [log2_mul_pos hpx hwy]
          ring
      rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, W.sum_one x, one_mul]
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Mutual information across a DMC: `I(X; Y) = H(Y) - ∑ x, P(x) H(W(·|x))`. -/
lemma mutualInfo_dmc_joint {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (P : ProbDist α) :
    mutualInfo (W.joint P) =
      shannonEntropy (W.joint P).snd - ∑ x : α, P.pmf x * shannonEntropy (dmcRowDist W x) := by
  unfold mutualInfo
  rw [dmc_joint_fst, shannonEntropy_dmc_joint]
  ring

/-- Output coordinate marginal of `tvDMC V` equals `(V i).joint (P.map (· i))`.snd. -/
lemma tvDMC_output_marginal {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (V : Fin n → DMC α β) (P : ProbDist (Fin n → α)) (i : Fin n) :
    ((tvDMC V).joint P).snd.map (fun y => y i) =
      ((V i).joint (P.map (fun x => x i))).snd := by
  classical
  unfold ProbDist.map ProbDist.snd DMC.joint tvDMC
  congr; funext b; dsimp only
  -- Rewrite LHS by swapping sums over y and x
  trans (∑ x : Fin n → α, P.pmf x * ∑ y : Fin n → β, if y i = b then ∏ j : Fin n, (V j).trans (x j) (y j) else 0)
  · have hite : ∀ a : Fin n → β,
        (if a i = b then ∑ x : Fin n → α, P.pmf x * ∏ j : Fin n, (V j).trans (x j) (a j) else 0) =
        ∑ x : Fin n → α, P.pmf x * (if a i = b then ∏ j : Fin n, (V j).trans (x j) (a j) else 0) := by
      intro a; split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
  have hinner : ∀ x : Fin n → α,
      (∑ y : Fin n → β, if y i = b then ∏ j : Fin n, (V j).trans (x j) (y j) else 0) =
        (V i).trans (x i) b := by
    intro x
    have hprod : ∑ y : Fin n → β, (∏ j : Fin n, if j = i then (if y j = b then (V j).trans (x j) (y j) else 0)
        else (V j).trans (x j) (y j)) =
        ∏ j : Fin n, ∑ yj : β, (if j = i then (if yj = b then (V j).trans (x j) yj else 0)
          else (V j).trans (x j) yj) :=
      (Fintype.prod_sum (fun j yj => if j = i then (if yj = b then (V j).trans (x j) yj else 0)
        else (V j).trans (x j) yj)).symm
    have hlhs : (∑ y : Fin n → β, if y i = b then ∏ j : Fin n, (V j).trans (x j) (y j) else 0) =
        ∑ y : Fin n → β, (∏ j : Fin n, if j = i then (if y j = b then (V j).trans (x j) (y j) else 0)
          else (V j).trans (x j) (y j)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y i = b
      · rw [if_pos hy]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [hy]
        · simp [hji]
      · rw [if_neg hy]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hy])
    rw [hlhs, hprod, Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji, (V j).sum_one]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  -- Match RHS
  trans (∑ a : α, (∑ x : Fin n → α, if x i = a then P.pmf x else 0) * (V i).trans a b)
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (x i)]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rfl

/-- Memoryless single-letterization for time-varying product channels `tvDMC V`:
    `I(X^n; Y^n) ≤ ∑ i, I(X_i; Y_i)`. -/
theorem tvDMC_mutualInfo_le_sum {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (V : Fin n → DMC α β) (P : ProbDist (Fin n → α)) :
    mutualInfo ((tvDMC V).joint P) ≤
      ∑ i : Fin n, mutualInfo ((V i).joint (P.map (fun x => x i))) := by
  rw [mutualInfo_dmc_joint]
  have hrow : ∀ x : Fin n → α,
      shannonEntropy (dmcRowDist (tvDMC V) x) =
        ∑ i : Fin n, shannonEntropy (dmcRowDist (V i) (x i)) := fun x => by
    have heq : dmcRowDist (tvDMC V) x = piProdDist (fun i => dmcRowDist (V i) (x i)) := rfl
    rw [heq, shannonEntropy_piProdDist]
  have hcond : ∑ x : Fin n → α, P.pmf x * shannonEntropy (dmcRowDist (tvDMC V) x) =
      ∑ i : Fin n, ∑ a : α, (P.map (fun x => x i)).pmf a * shannonEntropy (dmcRowDist (V i) a) := by
    simp_rw [hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    classical
    unfold ProbDist.map
    dsimp only
    trans (∑ a : α, ∑ x : Fin n → α, if x i = a then P.pmf x * shannonEntropy (dmcRowDist (V i) a) else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x i)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  have hout : shannonEntropy ((tvDMC V).joint P).snd ≤
      ∑ i : Fin n, shannonEntropy (((V i).joint (P.map (fun x => x i))).snd) := by
    calc shannonEntropy ((tvDMC V).joint P).snd
        ≤ ∑ i : Fin n, shannonEntropy (((tvDMC V).joint P).snd.map (fun y => y i)) :=
          shannonEntropy_fin_le_sum n _
      _ = ∑ i : Fin n, shannonEntropy (((V i).joint (P.map (fun x => x i))).snd) := by
          refine Finset.sum_congr rfl fun i _ => by rw [tvDMC_output_marginal]
  simp_rw [mutualInfo_dmc_joint, Finset.sum_sub_distrib]
  linarith

/-- Precomposition identity: `I(C; Y) = I(enc(C); Y)` for `W ∘ enc`. -/
lemma dmcPre_mutualInfo_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (W : DMC α β) (P : ProbDist γ) (enc : γ → α) :
    mutualInfo ((dmcPre W enc).joint P) = mutualInfo (W.joint (P.map enc)) := by
  rw [mutualInfo_dmc_joint, mutualInfo_dmc_joint]
  have hsnd : ((dmcPre W enc).joint P).snd = (W.joint (P.map enc)).snd := by
    classical
    unfold ProbDist.snd DMC.joint dmcPre ProbDist.map
    congr; funext y; dsimp only
    trans (∑ a : α, ∑ c : γ, if enc c = a then P.pmf c * W.trans a y else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (enc c)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
  have hcond : ∑ c : γ, P.pmf c * shannonEntropy (dmcRowDist (dmcPre W enc) c) =
      ∑ a : α, (P.map enc).pmf a * shannonEntropy (dmcRowDist W a) := by
    classical
    unfold ProbDist.map
    dsimp only
    trans (∑ a : α, ∑ c : γ, if enc c = a then P.pmf c * shannonEntropy (dmcRowDist W a) else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (enc c)]
      · simp [dmcRowDist, dmcPre]
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
  rw [hsnd, hcond]

/-- Mutual information of a constant channel `x ↦ Q` is `0`. -/
lemma mutualInfo_const_dmc {α β : Type*} [Fintype α] [Fintype β]
    (Q : ProbDist β) (P : ProbDist α) :
    let Wconst : DMC α β := { trans := fun _ y => Q.pmf y, nonneg := fun _ y => Q.nonneg y, sum_one := fun _ => Q.sum_one }
    mutualInfo (Wconst.joint P) = 0 := by
  dsimp only
  rw [mutualInfo_dmc_joint]
  have hsnd : (({ trans := fun _ y => Q.pmf y, nonneg := fun _ y => Q.nonneg y, sum_one := fun _ => Q.sum_one } : DMC α β).joint P).snd = Q := by
    unfold ProbDist.snd DMC.joint; congr; funext y; dsimp only
    rw [← Finset.sum_mul, P.sum_one, one_mul]
  have hrow : ∀ x : α, dmcRowDist
      ({ trans := fun _ y => Q.pmf y, nonneg := fun _ y => Q.nonneg y, sum_one := fun _ => Q.sum_one } : DMC α β) x = Q := by
    intro x; rfl
  rw [hsnd]
  simp_rw [hrow, ← Finset.sum_mul, P.sum_one, one_mul, sub_self]

/-- Conditional mixture `P(x, y, z) = P_z(z) Q_z(x, y)` and its conditional mutual information. -/
def mixDist {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Pz : ProbDist γ) (Q : γ → ProbDist (α × β)) : ProbDist (α × β × γ) where
  pmf := fun t => Pz.pmf t.2.2 * (Q t.2.2).pmf (t.1, t.2.1)
  nonneg := fun t => mul_nonneg (Pz.nonneg t.2.2) ((Q t.2.2).nonneg (t.1, t.2.1))
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc ∑ y : β, ∑ x : α, ∑ z : γ, Pz.pmf z * (Q z).pmf (x, y)
        = ∑ z : γ, Pz.pmf z * ∑ x : α, ∑ y : β, (Q z).pmf (x, y) := by
          trans (∑ y : β, ∑ z : γ, ∑ x : α, Pz.pmf z * (Q z).pmf (x, y))
          · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
      _ = ∑ z : γ, Pz.pmf z * 1 := by
          refine Finset.sum_congr rfl fun z _ => by rw [← Fintype.sum_prod_type, (Q z).sum_one]
      _ = 1 := by simp [Pz.sum_one]

lemma condMutualInfo_mixDist {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Pz : ProbDist γ) (Q : γ → ProbDist (α × β)) :
    condMutualInfo (mixDist Pz Q) = ∑ z : γ, Pz.pmf z * mutualInfo (Q z) := by
  let W : DMC γ (α × β) :=
    { trans := fun z xy => (Q z).pmf xy
      nonneg := fun z xy => (Q z).nonneg xy
      sum_one := fun z => (Q z).sum_one }
  let W₁ : DMC γ α :=
    { trans := fun z x => (Q z).fst.pmf x
      nonneg := fun z x => (Q z).fst.nonneg x
      sum_one := fun z => (Q z).fst.sum_one }
  let W₂ : DMC γ β :=
    { trans := fun z y => (Q z).snd.pmf y
      nonneg := fun z y => (Q z).snd.nonneg y
      sum_one := fun z => (Q z).snd.sum_one }
  let e : (γ × (α × β)) ≃ (α × β × γ) :=
    { toFun := fun t => (t.2.1, t.2.2, t.1)
      invFun := fun t => (t.2.2, (t.1, t.2.1))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hfull : (W.joint Pz).map e = mixDist Pz Q := by
    classical
    unfold ProbDist.map DMC.joint mixDist W
    congr; funext ⟨x, y, z⟩; dsimp only
    rw [Finset.sum_eq_single (z, (x, y))]
    · simp [e]
    · intro t _ hne
      split_ifs with h
      · exfalso; apply hne; have := congrArg e.symm h; simpa [e] using this
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hxz : (mixDist Pz Q).map (fun t => (t.1, t.2.2)) = (W₁.joint Pz).map Prod.swap := by
    classical
    unfold ProbDist.map DMC.joint mixDist W₁ ProbDist.fst
    congr; funext ⟨x, z⟩; dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · symm; rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single x]
        · simp only [Prod.swap_prod_mk, ↓reduceIte, Prod.mk.injEq, true_and]
          simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [← Finset.mul_sum]
        · intro x' _ hx'; simp [hx']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z' _ hz'; refine Finset.sum_eq_zero fun x' _ => by simp [hz']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z' _ => by simp [hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hyz : (mixDist Pz Q).map (fun t => (t.2.1, t.2.2)) = (W₂.joint Pz).map Prod.swap := by
    classical
    unfold ProbDist.map DMC.joint mixDist W₂ ProbDist.snd
    congr; funext ⟨y, z⟩; dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    symm; rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single y]
      · simp only [Prod.swap_prod_mk, ↓reduceIte]
        symm
        trans (∑ x : α, Pz.pmf z * (Q z).pmf (x, y))
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; refine Finset.sum_eq_zero fun z' _ => by simp [hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← Finset.mul_sum]
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z' _ hz'; refine Finset.sum_eq_zero fun y' _ => by simp [hz']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hz : (mixDist Pz Q).map (fun t => t.2.2) = Pz := by
    classical
    unfold ProbDist.map mixDist
    congr; funext z; dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [← Finset.mul_sum]
    rw [← Fintype.sum_prod_type, (Q z).sum_one, mul_one]
  unfold condMutualInfo mutualInfo; dsimp only
  rw [hxz, hyz, hz, ← hfull, shannonEntropy_map_equiv e, shannonEntropy_swap, shannonEntropy_swap,
    shannonEntropy_dmc_joint W Pz, shannonEntropy_dmc_joint W₁ Pz, shannonEntropy_dmc_joint W₂ Pz]
  have hr : ∀ z, dmcRowDist W z = Q z := fun _ => rfl
  have hr1 : ∀ z, dmcRowDist W₁ z = (Q z).fst := fun _ => rfl
  have hr2 : ∀ z, dmcRowDist W₂ z = (Q z).snd := fun _ => rfl
  simp_rw [hr, hr1, hr2, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-! ### Phase Marginals and Shifted-Index Identities -/

/-- Phase marginal `p^{(j)} ∈ Δ(X)` of `enc(M)_j` under uniform `M : Fin M`. -/
noncomputable def phaseMarginal {X : Type*} [Fintype X] {M n : ℕ} (hM : 0 < M)
    (enc : Fin M → Fin n → X) (j : Fin n) : ProbDist X :=
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  (ProbDist.uniform (α := Fin M)).map (fun m => enc m j)

/-- Coordinate modulo `n` accessed at window position `t` under delay `δ ≤ d < n`. -/
def shiftedCoord {n d : ℕ} (hd : d < n) (δ : ℕ) (hδ : δ ≤ d) (t : Fin (n + d)) : Fin n :=
  ⟨(t.val + n - δ) % n, Nat.mod_lt _ (by omega)⟩

/-- In all three branches of `shiftedSym`, the codeword coordinate is `shiftedCoord`. -/
lemma shiftedSym_coord_eq {X : Type*} {n d M : ℕ} (hd : d < n)
    (enc : Fin M → Fin n → X) (mp mc mn : Fin M) (δ : ℕ) (hδ : δ ≤ d) (t : Fin (n + d)) :
    shiftedSym hd enc mp mc mn δ hδ t =
      if t.val < δ then enc mp (shiftedCoord hd δ hδ t)
      else if t.val < δ + n then enc mc (shiftedCoord hd δ hδ t)
      else enc mn (shiftedCoord hd δ hδ t) := by
  unfold shiftedSym shiftedCoord
  by_cases h1 : t.val < δ
  · rw [dif_pos h1, if_pos h1]
    congr 1; apply Fin.ext; dsimp only
    rw [show t.val + n - δ = n - δ + t.val by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [dif_neg h1, if_neg h1]
    by_cases h2 : t.val < δ + n
    · rw [dif_pos h2, if_pos h2]
      congr 1; apply Fin.ext; dsimp only
      rw [show t.val + n - δ = (t.val - δ) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [dif_neg h2, if_neg h2]
      congr 1; apply Fin.ext; dsimp only
      rw [show t.val + n - δ = (t.val - δ - n) + 2 * n by omega,
        show (t.val - δ - n) + 2 * n = (t.val - δ - n) + n * 2 by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- In `multiBlockSym`, the codeword coordinate at `t ∈ Fin (B*n + d)` is `(t + n - δ) % n`. -/
lemma multiBlockSym_coord_eq {X : Type*} {B n d M : ℕ} (hd : d < n)
    (enc : Fin M → Fin n → X) (mp : Fin M) (ms : Fin B → Fin M) (mn : Fin M)
    (δ : ℕ) (hδ : δ ≤ d) (t : Fin (B * n + d)) :
    multiBlockSym hd enc mp ms mn δ hδ t =
      if h1 : t.val < δ then
        enc mp ⟨(t.val + n - δ) % n, Nat.mod_lt _ (by omega)⟩
      else if h2 : t.val < δ + B * n then
        enc (ms ⟨(t.val - δ) / n, Nat.div_lt_of_lt_mul (by have : B * n = n * B := Nat.mul_comm B n; omega)⟩)
          ⟨(t.val + n - δ) % n, Nat.mod_lt _ (by omega)⟩
      else
        enc mn ⟨(t.val + n - δ) % n, Nat.mod_lt _ (by omega)⟩ := by
  unfold multiBlockSym
  by_cases h1 : t.val < δ
  · rw [dif_pos h1, dif_pos h1]
    congr 1; apply Fin.ext; dsimp only
    rw [show t.val + n - δ = n - δ + t.val by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : t.val < δ + B * n
    · rw [dif_pos h2, dif_pos h2]
      congr 1; apply Fin.ext; dsimp only
      rw [show t.val + n - δ = (t.val - δ) + n by omega, Nat.add_mod_right]
    · rw [dif_neg h2, dif_neg h2]
      congr 1; apply Fin.ext; dsimp only
      rw [show t.val + n - δ = (t.val - δ - B * n) + n * (B + 1) by
            have hBn : n * (B + 1) = B * n + n := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
            omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- On the sub-window `t ↦ blk * n + t`, `multiBlockSym` reproduces `shiftedSym` with
    `(prev, curr, next)` given by the adjacent blocks. -/
lemma multiBlockSym_subwindow {X : Type*} {B n d M : ℕ} (hd : d < n)
    (enc : Fin M → Fin n → X) (mp : Fin M) (ms : Fin B → Fin M) (mn : Fin M)
    (δ : ℕ) (hδ : δ ≤ d) (blk : Fin B) (t : Fin (n + d)) :
    let prev : Fin M := if h : blk.val = 0 then mp else ms ⟨blk.val - 1, by omega⟩
    let next : Fin M := if h : blk.val + 1 < B then ms ⟨blk.val + 1, h⟩ else mn
    multiBlockSym hd enc mp ms mn δ hδ
      ⟨blk.val * n + t.val, by
        have h1 : (blk.val + 1) * n ≤ B * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt blk.isLt)
        rw [Nat.add_mul, one_mul] at h1; omega⟩ =
      shiftedSym hd enc prev (ms blk) next δ hδ t := by
  dsimp only
  unfold multiBlockSym shiftedSym
  have hn : 0 < n := by omega
  by_cases h1 : t.val < δ
  · rw [dif_pos h1]
    by_cases hb0 : blk.val = 0
    · rw [dif_pos (by simp [hb0, h1]), dif_pos hb0]
      congr 1; apply Fin.ext; dsimp only; simp [hb0]
    · have hbn_ge : n ≤ blk.val * n := by
        have := Nat.mul_le_mul_right n (show 1 ≤ blk.val by omega); rwa [one_mul] at this
      have hle_Bn : (blk.val + 1) * n ≤ B * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt blk.isLt)
      rw [Nat.add_mul, one_mul] at hle_Bn
      rw [dif_neg (show ¬ (blk.val * n + t.val < δ) by omega),
          dif_pos (show blk.val * n + t.val < δ + B * n by omega), dif_neg hb0]
      have hsub : blk.val * n + t.val - δ = n * (blk.val - 1) + (n - δ + t.val) := by
        have : blk.val * n = (blk.val - 1) * n + n := by
          conv_lhs => rw [show blk.val = (blk.val - 1) + 1 by omega, Nat.add_mul, one_mul]
        rw [Nat.mul_comm n (blk.val - 1)]; omega
      have hdiv : (blk.val * n + t.val - δ) / n = blk.val - 1 := by
        rw [hsub, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (blk.val * n + t.val - δ) % n = n - δ + t.val := by
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      congr 1
      · congr 1; apply Fin.ext; exact hdiv
      · apply Fin.ext; exact hmod
  · rw [dif_neg h1]
    by_cases h2 : t.val < δ + n
    · have hle_Bn : (blk.val + 1) * n ≤ B * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt blk.isLt)
      rw [Nat.add_mul, one_mul] at hle_Bn
      rw [dif_pos h2, dif_neg (show ¬ (blk.val * n + t.val < δ) by omega),
          dif_pos (show blk.val * n + t.val < δ + B * n by omega)]
      have hsub : blk.val * n + t.val - δ = n * blk.val + (t.val - δ) := by
        rw [Nat.mul_comm n blk.val]; omega
      have hdiv : (blk.val * n + t.val - δ) / n = blk.val := by
        rw [hsub, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (blk.val * n + t.val - δ) % n = t.val - δ := by
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      congr 1
      · congr 1; apply Fin.ext; exact hdiv
      · apply Fin.ext; exact hmod
    · rw [dif_neg h2]
      by_cases hbn : blk.val + 1 < B
      · have hle_Bn : (blk.val + 2) * n ≤ B * n := Nat.mul_le_mul_right n (by omega)
        have hmul2 : (blk.val + 2) * n = blk.val * n + n + n := by
          rw [show blk.val + 2 = (blk.val + 1) + 1 by omega, Nat.add_mul, one_mul, Nat.add_mul, one_mul]
        rw [hmul2] at hle_Bn
        rw [dif_neg (show ¬ (blk.val * n + t.val < δ) by omega),
            dif_pos (show blk.val * n + t.val < δ + B * n by omega), dif_pos hbn]
        have hsub : blk.val * n + t.val - δ = n * (blk.val + 1) + (t.val - δ - n) := by
          rw [Nat.mul_comm n (blk.val + 1), Nat.add_mul, one_mul]; omega
        have hdiv : (blk.val * n + t.val - δ) / n = blk.val + 1 := by
          rw [hsub, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero]
        have hmod : (blk.val * n + t.val - δ) % n = t.val - δ - n := by
          rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        congr 1
        · congr 1; apply Fin.ext; exact hdiv
        · apply Fin.ext; exact hmod
      · have hlast : blk.val + 1 = B := by omega
        have hBn_eq : B * n = blk.val * n + n := by
          calc B * n = (blk.val + 1) * n := congrArg (· * n) hlast.symm
            _ = blk.val * n + n := by rw [Nat.add_mul, one_mul]
        rw [dif_neg (show ¬ (blk.val * n + t.val < δ) by omega),
            dif_neg (show ¬ (blk.val * n + t.val < δ + B * n) by omega), dif_neg hbn]
        congr 1; apply Fin.ext; dsimp only; omega

/-! ### Lemma 2: Per-Delay Phase-Profile Outer Bound (`S = {1}`, `S = {2}`, `S = {1, 2}`) -/

/-- Helper: `∑ x₂, q(x₂) * I(X₁; Y | X₂ = x₂) = macF_S W .s1 p q`. -/
lemma macF_S_s1_eq_avg {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (p : ProbDist X₁) (q : ProbDist X₂) :
    macF_S W .s1 p q =
      ∑ x₂ : X₂, q.pmf x₂ *
        mutualInfo (({ trans := fun x₁ y => W.trans (x₁, x₂) y
                       nonneg := fun x₁ y => W.nonneg (x₁, x₂) y
                       sum_one := fun x₁ => W.sum_one (x₁, x₂) } : DMC X₁ Y).joint p) := by
  let Wslice (x₂ : X₂) : DMC X₁ Y :=
    { trans := fun x₁ y => W.trans (x₁, x₂) y
      nonneg := fun x₁ y => W.nonneg (x₁, x₂) y
      sum_one := fun x₁ => W.sum_one (x₁, x₂) }
  have hmix : ((W.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))) =
      mixDist q (fun x₂ => (Wslice x₂).joint p) := by
    classical
    unfold ProbDist.map DMC.joint ProbDist.prod mixDist Wslice
    congr; funext ⟨x₁, y, x₂⟩; dsimp only
    rw [Finset.sum_eq_single ((x₁, x₂), y)]
    · simp only [↓reduceIte]; ring
    · intro t _ hne
      split_ifs with h
      · exfalso; apply hne
        rcases t with ⟨⟨a, b⟩, c⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  dsimp only [macF_S]
  rw [hmix, condMutualInfo_mixDist]

/-- Single-block error with an informed decoder that knows `(m₁p, m₁n, m₂p, m₂n)`.
    Specializes to `asyncMacBlockError` when `dec` ignores the boundary messages. -/
noncomputable def informedBlockError {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {n d M₁ M₂ : ℕ} (hd : d < n)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (dec : Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → (Fin (n + d) → Y) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) : ℝ :=
  if M₁ = 0 ∨ M₂ = 0 then 0 else
    ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
      ∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
        ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
          ∑ y : Fin (n + d) → Y,
            if dec m₁p m₁n m₂p m₂n y ≠ (m₁c, m₂c) then
              (W.power (n + d)).trans
                (fun i => (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ i,
                           shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ i)) y
            else 0

set_option maxHeartbeats 800000 in
/-- Lemma 2 for `S = {1}` (informed decoder): per-delay phase-profile bound for user 1. -/
theorem lemma2_phase_converse_s1_informed {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {n d M₁ M₂ : ℕ} (hd : d < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (dec : Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → (Fin (n + d) → Y) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) :
    let pe := informedBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂
    let p₁ := phaseMarginal hM₁ enc₁
    let p₂ := phaseMarginal hM₂ enc₂
    (1 - pe) * log2 (M₁ : ℝ) - 1 ≤
      ∑ j : Fin n, macF_S W .s1 (p₁ j)
        (p₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) := by
  classical
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  let U₁ := ProbDist.uniform (α := Fin M₁)
  let U₂ := ProbDist.uniform (α := Fin M₂)
  -- Genie `W_gen = (m₁p, m₁n, m₂p, m₂c, m₂n)`
  let Wgen := Fin M₁ × Fin M₁ × Fin M₂ × Fin M₂ × Fin M₂
  haveI : Nonempty Wgen := ⟨(⟨0, hM₁⟩, ⟨0, hM₁⟩, ⟨0, hM₂⟩, ⟨0, hM₂⟩, ⟨0, hM₂⟩)⟩
  let Pgen : ProbDist Wgen := ProbDist.uniform
  -- Channel from `m₁c` to `Y^{n+d}` given `w : Wgen`
  let Vw (w : Wgen) (t : Fin (n + d)) : DMC (Fin M₁) Y :=
    { trans := fun m₁c y =>
        W.trans (shiftedSym hd enc₁ w.1 m₁c w.2.1 d₁ hd₁ t,
                 shiftedSym hd enc₂ w.2.2.1 w.2.2.2.1 w.2.2.2.2 d₂ hd₂ t) y
      nonneg := fun _ _ => W.nonneg _ _
      sum_one := fun _ => W.sum_one _ }
  let Qw (w : Wgen) : ProbDist (Fin M₁ × (Fin (n + d) → Y)) :=
    (dmcPre (tvDMC (Vw w)) (fun m₁c _ => m₁c)).joint U₁
  let mix := mixDist Pgen Qw
  -- Apply Fano to `R₁ := mix.map (fun t => (t.1, (t.2.1, t.2.2)))` with `g₁ (y, w) := (dec y).1`
  let R₁ : ProbDist (Fin M₁ × ((Fin (n + d) → Y) × Wgen)) :=
    mix.map (fun t => (t.1, (t.2.1, t.2.2)))
  let g₁ : (Fin (n + d) → Y) × Wgen → Fin M₁ :=
    fun yw => (dec yw.2.1 yw.2.2.1 yw.2.2.2.1 yw.2.2.2.2.2 yw.1).1
  have hfano := fano_inequality_card R₁ g₁
  have hbin : binaryEntropy (estErrorProb R₁ g₁) ≤ 1 :=
    InfoTheory.Known.binaryEntropy_le_one (estErrorProb_nonneg R₁ g₁) (estErrorProb_le_one R₁ g₁)
  -- `R₁.fst = U₁`, so `H(R₁.fst) = log2 M₁`
  have hR₁_fst : R₁.fst = U₁ := by
    unfold R₁ ProbDist.fst ProbDist.map mix mixDist Qw dmcPre DMC.joint tvDMC
    congr; funext m₁c; dsimp only
    rw [Fintype.sum_prod_type]
    have hstep : ∀ y : Fin (n + d) → Y, ∀ w : Wgen,
        (∑ t : Fin M₁ × (Fin (n + d) → Y) × Wgen,
          if (t.1, (t.2.1, t.2.2)) = (m₁c, (y, w)) then
            Pgen.pmf t.2.2 * (U₁.pmf t.1 * ∏ i : Fin (n + d), (Vw t.2.2 i).trans t.1 (t.2.1 i))
          else 0) =
        Pgen.pmf w * (U₁.pmf m₁c * ∏ i : Fin (n + d), (Vw w i).trans m₁c (y i)) := by
      intro y w
      rw [Finset.sum_eq_single (m₁c, y, w)]
      · simp
      · intro t _ hne; split_ifs with h
        · exfalso; apply hne
          rcases t with ⟨a, b, c⟩; simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩; rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstep_sum : (∑ y : Fin (n + d) → Y, ∑ w : Wgen,
        ∑ t : Fin M₁ × (Fin (n + d) → Y) × Wgen,
          if (t.1, (t.2.1, t.2.2)) = (m₁c, (y, w)) then
            Pgen.pmf t.2.2 * (U₁.pmf t.1 * ∏ i : Fin (n + d), (Vw t.2.2 i).trans t.1 (t.2.1 i))
          else 0) =
        ∑ y : Fin (n + d) → Y, ∑ w : Wgen,
          Pgen.pmf w * (U₁.pmf m₁c * ∏ i : Fin (n + d), (Vw w i).trans m₁c (y i)) :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => hstep y w
    trans (∑ y : Fin (n + d) → Y, ∑ w : Wgen,
      Pgen.pmf w * (U₁.pmf m₁c * ∏ i : Fin (n + d), (Vw w i).trans m₁c (y i)))
    · exact (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ =>
        Finset.sum_congr rfl fun t _ => by
          by_cases h : (t.1, (t.2.1, t.2.2)) = (m₁c, (y, w)) <;> simp [h]).trans hstep_sum
    rw [Finset.sum_comm]
    calc ∑ w : Wgen, ∑ y : Fin (n + d) → Y, Pgen.pmf w * (U₁.pmf m₁c * ∏ i, (Vw w i).trans m₁c (y i))
        = ∑ w : Wgen, Pgen.pmf w * (U₁.pmf m₁c * ∑ y : Fin (n + d) → Y, ∏ i, (Vw w i).trans m₁c (y i)) := by
          refine Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ w : Wgen, Pgen.pmf w * U₁.pmf m₁c := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Fintype.prod_sum, Finset.prod_eq_one (fun i _ => (Vw w i).sum_one m₁c), mul_one]
      _ = U₁.pmf m₁c := by rw [← Finset.sum_mul, Pgen.sum_one, one_mul]
  have hHR₁ : shannonEntropy R₁.fst = log2 (M₁ : ℝ) := by
    rw [hR₁_fst]
    simpa [Fintype.card_fin] using (shannonEntropy_eq_log2_card_iff U₁).mpr rfl
  -- `estErrorProb R₁ g₁ ≤ asyncMacBlockError`
  have hpe_le : estErrorProb R₁ g₁ ≤ informedBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ := by
    unfold estErrorProb R₁ ProbDist.map mix mixDist Qw dmcPre DMC.joint tvDMC informedBlockError
    have hMne : ¬ (M₁ = 0 ∨ M₂ = 0) := by omega
    simp only [hMne, ↓reduceIte]
    -- Simplify R₁.pmf (m₁c, (y, w))
    have hpmf : ∀ m₁c y w,
        (∑ t : Fin M₁ × (Fin (n + d) → Y) × Wgen,
          if (t.1, (t.2.1, t.2.2)) = (m₁c, (y, w)) then
            Pgen.pmf t.2.2 * (U₁.pmf t.1 * ∏ i : Fin (n + d), (Vw t.2.2 i).trans t.1 (t.2.1 i))
          else 0) =
        ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
          (W.power (n + d)).trans
            (fun i => (shiftedSym hd enc₁ w.1 m₁c w.2.1 d₁ hd₁ i,
                       shiftedSym hd enc₂ w.2.2.1 w.2.2.2.1 w.2.2.2.2 d₂ hd₂ i)) y := by
      intro m₁c y w
      rw [Finset.sum_eq_single (m₁c, y, w)]
      · simp only [↓reduceIte, Pgen, U₁, ProbDist.uniform, Fintype.card_prod, Fintype.card_fin,
          DMC.power, Vw, Nat.cast_mul, Nat.cast_pow, Wgen]
        ring
      · intro t _ hne; split_ifs with h
        · exfalso; apply hne
          rcases t with ⟨a, b, c⟩; simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩; rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hpmf_sum : (∑ m₁c : Fin M₁, ∑ y : Fin (n + d) → Y, ∑ w : Wgen,
        if g₁ (y, w) ≠ m₁c then
          ∑ t : Fin M₁ × (Fin (n + d) → Y) × Wgen,
            if (t.1, (t.2.1, t.2.2)) = (m₁c, (y, w)) then
              Pgen.pmf t.2.2 * (U₁.pmf t.1 * ∏ i : Fin (n + d), (Vw t.2.2 i).trans t.1 (t.2.1 i))
            else 0
        else 0) =
      ∑ m₁c : Fin M₁, ∑ y : Fin (n + d) → Y, ∑ w : Wgen,
        if g₁ (y, w) ≠ m₁c then
          ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
            (W.power (n + d)).trans
              (fun i => (shiftedSym hd enc₁ w.1 m₁c w.2.1 d₁ hd₁ i,
                         shiftedSym hd enc₂ w.2.2.1 w.2.2.2.1 w.2.2.2.2 d₂ hd₂ i)) y
        else 0 :=
      Finset.sum_congr rfl fun m₁c _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by
        split_ifs <;> [exact hpmf m₁c y w; rfl]
    refine le_trans (le_of_eq (Eq.trans ?_ hpmf_sum)) ?_
    · refine Finset.sum_congr rfl fun m₁c _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : g₁ (y, w) ≠ m₁c
      · rw [if_pos h1, if_pos h1, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
      · rw [if_neg h1, if_neg h1]
    -- Reorder sums to match asyncMacBlockError
    rw [Finset.mul_sum]
    trans (∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
        ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
        ∑ y : Fin (n + d) → Y,
          if (dec m₁p m₁n m₂p m₂n y).1 ≠ m₁c then
            ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
              (W.power (n + d)).trans
                (fun i => (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ i,
                           shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ i)) y
          else 0)
    · -- Rearrange sums on LHS
      rw [Finset.sum_comm]
      -- Swap m₁c and y, then unpack Wgen
      have hr1 : ∀ m₁c : Fin M₁,
          (∑ y : Fin (n + d) → Y, ∑ w : Wgen,
            if g₁ (y, w) ≠ m₁c then
              ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
                (W.power (n + d)).trans
                  (fun i => (shiftedSym hd enc₁ w.1 m₁c w.2.1 d₁ hd₁ i,
                             shiftedSym hd enc₂ w.2.2.1 w.2.2.2.1 w.2.2.2.2 d₂ hd₂ i)) y
            else 0) =
          ∑ m₁p : Fin M₁, ∑ m₁n : Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
          ∑ y : Fin (n + d) → Y,
            if (dec m₁p m₁n m₂p m₂n y).1 ≠ m₁c then
              ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
                (W.power (n + d)).trans
                  (fun i => (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ i,
                             shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ i)) y
            else 0 := by
        intro m₁c
        rw [Finset.sum_comm]
        dsimp only [Wgen]
        simp_rw [Fintype.sum_prod_type]
        rfl
      rw [Finset.sum_comm]
      simp_rw [hr1]
      rw [Finset.sum_comm]
    · refine Finset.sum_le_sum fun m₁p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m₁c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m₁n _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m₂p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m₂c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m₂n _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h1; rw [not_not.mp h2]
      · exact mul_nonneg (by positivity) ((W.power (n + d)).nonneg _ y)
      · rw [mul_zero]
  -- `mutualInfo R₁ = condMutualInfo mix = ∑ w, Pgen(w) * mutualInfo (Qw w)`
  have hmi_eq : mutualInfo R₁ = ∑ w : Wgen, Pgen.pmf w * mutualInfo (Qw w) := by
    rw [← condMutualInfo_mixDist Pgen Qw]
    unfold mutualInfo condMutualInfo; dsimp only
    let e : (Fin M₁ × (Fin (n + d) → Y) × Wgen) ≃ (Fin M₁ × ((Fin (n + d) → Y) × Wgen)) :=
      Equiv.refl _
    have h1 : shannonEntropy R₁ = shannonEntropy mix := shannonEntropy_map_equiv e mix
    have h2 : R₁.snd = mix.map (fun t => (t.2.1, t.2.2)) := by
      rw [← probDist_map_snd]; dsimp only [R₁]; rw [map_comp_eq]; rfl
    have h3 : mix.map (fun t => (t.1, t.2.2)) = U₁.prod Pgen := by
      unfold ProbDist.map ProbDist.prod mix mixDist Qw dmcPre DMC.joint tvDMC
      congr; funext ⟨m₁c, w⟩; dsimp only
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single m₁c]
      · simp only [Prod.mk.injEq, true_and]
        simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Fintype.prod_sum,
          Finset.prod_eq_one (fun i _ => (Vw w i).sum_one m₁c), mul_one, mul_comm]
      · intro a _ ha; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun w' _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h4 : mix.map (fun t => t.2.2) = Pgen := by
      unfold ProbDist.map mix mixDist
      congr; funext w; dsimp only
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [← Finset.mul_sum]
      rw [← Fintype.sum_prod_type, (Qw w).sum_one, mul_one]; rfl
    rw [hR₁_fst, h1, h2, h3, h4, shannonEntropy_prod]
    ring
  -- Bound each `mutualInfo (Qw w)` by `∑ t : Fin (n + d), mutualInfo ((Vw w t).joint U₁)`
  have hQ_le : ∀ w : Wgen, mutualInfo (Qw w) ≤ ∑ t : Fin (n + d), mutualInfo ((Vw w t).joint U₁) := by
    intro w
    dsimp only [Qw]
    rw [dmcPre_mutualInfo_eq]
    have hsub := tvDMC_mutualInfo_le_sum (Vw w) (U₁.map (fun m₁c (_ : Fin (n + d)) => m₁c))
    have hmarg : ∀ t : Fin (n + d),
        (U₁.map (fun m₁c (_ : Fin (n + d)) => m₁c)).map (fun f => f t) = U₁ := fun t => by
      rw [map_comp_eq]; change U₁.map id = U₁
      unfold ProbDist.map; congr; funext a; dsimp only [id]
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl]; rfl
      · intro b _ hb; rw [if_neg hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hmarg] at hsub
    exact hsub
  -- For each `t`, bound `∑ w, Pgen(w) * mutualInfo ((Vw w t).joint U₁)`:
  -- vanishes outside `[d₁, d₁ + n)`, and equals `macF_S W .s1 (p₁ j) (p₂ (j + δ))` at `t = d₁ + j`!
  have hsum_le : ∑ w : Wgen, Pgen.pmf w * mutualInfo (Qw w) ≤
      ∑ j : Fin n, macF_S W .s1 (phaseMarginal hM₁ enc₁ j)
        (phaseMarginal hM₂ enc₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) := by
    calc ∑ w : Wgen, Pgen.pmf w * mutualInfo (Qw w)
        ≤ ∑ w : Wgen, Pgen.pmf w * ∑ t : Fin (n + d), mutualInfo ((Vw w t).joint U₁) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hQ_le w) (Pgen.nonneg w)
      _ = ∑ t : Fin (n + d), ∑ w : Wgen, Pgen.pmf w * mutualInfo ((Vw w t).joint U₁) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ j : Fin n, ∑ w : Wgen,
            Pgen.pmf w * mutualInfo ((Vw w ⟨d₁ + j.val, by omega⟩).joint U₁) := by
          let emb : Fin n → Fin (n + d) := fun j => ⟨d₁ + j.val, by omega⟩
          have hemb_inj : Function.Injective emb := fun a b h => by
            apply Fin.ext
            have := congrArg Fin.val h; dsimp only [emb] at this; omega
          have hsub_eq : ∑ t : Fin (n + d), ∑ w : Wgen, Pgen.pmf w * mutualInfo ((Vw w t).joint U₁) =
              ∑ t ∈ Finset.univ.image emb, ∑ w : Wgen, Pgen.pmf w * mutualInfo ((Vw w t).joint U₁) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
            have hout : t.val < d₁ ∨ d₁ + n ≤ t.val := by
              by_contra h
              push_neg at h
              apply ht
              rw [Finset.mem_image]
              exact ⟨⟨t.val - d₁, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
            refine Finset.sum_eq_zero fun w _ => ?_
            have hconst : ∀ m₁c : Fin M₁, (Vw w t).trans m₁c =
                (Vw w t).trans ⟨0, hM₁⟩ := fun m₁c => by
              funext y
              dsimp only [Vw]
              rcases hout with hlt | hge
              · simp [shiftedSym, hlt]
              · have hnot1 : ¬ t.val < d₁ := by omega
                have hnot2 : ¬ t.val < d₁ + n := by omega
                simp [shiftedSym, hnot1, hnot2]
            have hmi0 : mutualInfo ((Vw w t).joint U₁) = 0 := by
              let Q0 : ProbDist Y := dmcRowDist (Vw w t) ⟨0, hM₁⟩
              have hVeq : Vw w t = { trans := fun _ y => Q0.pmf y, nonneg := fun _ y => Q0.nonneg y, sum_one := fun _ => Q0.sum_one } := by
                unfold Vw Q0 dmcRowDist
                congr 1; funext m y; exact congrFun (hconst m) y
              rw [hVeq]; exact mutualInfo_const_dmc Q0 U₁
            rw [hmi0, mul_zero]
          rw [hsub_eq, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      _ = ∑ j : Fin n, macF_S W .s1 (phaseMarginal hM₁ enc₁ j)
            (phaseMarginal hM₂ enc₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          let t : Fin (n + d) := ⟨d₁ + j.val, by omega⟩
          let x2of : Wgen → X₂ := fun w => shiftedSym hd enc₂ w.2.2.1 w.2.2.2.1 w.2.2.2.2 d₂ hd₂ t
          let Wslice (x₂ : X₂) : DMC X₁ Y :=
            { trans := fun x₁ y => W.trans (x₁, x₂) y
              nonneg := fun x₁ y => W.nonneg (x₁, x₂) y
              sum_one := fun x₁ => W.sum_one (x₁, x₂) }
          have hVw_eq : ∀ w : Wgen,
              mutualInfo ((Vw w t).joint U₁) =
                mutualInfo ((Wslice (x2of w)).joint (phaseMarginal hM₁ enc₁ j)) := fun w => by
            have hpre : Vw w t = dmcPre (Wslice (x2of w)) (fun m₁c => enc₁ m₁c j) := by
              unfold Vw dmcPre Wslice
              congr 1; funext m₁c y
              dsimp only [x2of, shiftedSym]
              have hnot1 : ¬ t.val < d₁ := by dsimp [t]; omega
              have h2 : t.val < d₁ + n := by dsimp [t]; omega
              rw [dif_neg hnot1, dif_pos h2]
              have hidx : (⟨t.val - d₁, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [t]; omega)
              rw [hidx]
            rw [hpre, dmcPre_mutualInfo_eq]; rfl
          change ∑ w : Wgen, Pgen.pmf w * mutualInfo ((Vw w t).joint U₁) = _
          simp_rw [hVw_eq]
          rw [macF_S_s1_eq_avg]
          -- Show `Pgen.map x2of = phaseMarginal hM₂ enc₂ ⟨(j.val + d₁ + n - d₂) % n, _⟩`
          let k : Fin n := ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩
          have hcoord_eq : shiftedCoord hd d₂ hd₂ t = k := by
            apply Fin.ext; dsimp only [shiftedCoord, t, k]
            rw [show d₁ + j.val + n - d₂ = j.val + d₁ + n - d₂ by omega]
          have hmarg2 : Pgen.map x2of = phaseMarginal hM₂ enc₂ k := by
            unfold ProbDist.map phaseMarginal
            congr; funext x₂; dsimp only [x2of]
            simp_rw [shiftedSym_coord_eq hd enc₂ _ _ _ d₂ hd₂ t, hcoord_eq]
            simp only [Pgen, ProbDist.uniform, Wgen, Fintype.card_prod, Fintype.card_fin]
            have hM1' : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hM2' : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hpick_w : ∀ (e : Wgen ≃ Fin M₂ × (Fin M₁ × Fin M₁ × Fin M₂ × Fin M₂)),
                (∑ w : Wgen, if enc₂ (e w).1 k = x₂ then
                    (1 : ℝ) / ((M₁ * (M₁ * (M₂ * (M₂ * M₂))) : ℕ) : ℝ) else 0) =
                ∑ m₂ : Fin M₂, if enc₂ m₂ k = x₂ then (1 : ℝ) / (M₂ : ℝ) else 0 := fun e => by
              rw [Fintype.sum_equiv e (fun w => if enc₂ (e w).1 k = x₂ then
                  (1 : ℝ) / ((M₁ * (M₁ * (M₂ * (M₂ * M₂))) : ℕ) : ℝ) else 0)
                (fun p => if enc₂ p.1 k = x₂ then
                  (1 : ℝ) / ((M₁ * (M₁ * (M₂ * (M₂ * M₂))) : ℕ) : ℝ) else 0) (fun _ => rfl)]
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun m₂ _ => ?_
              split_ifs with hx
              · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                  nsmul_eq_mul, Nat.cast_mul]
                field_simp [hM1', hM2']
              · simp
            by_cases h1 : t.val < d₂
            · simp only [if_pos h1]
              exact hpick_w
                { toFun := fun w => (w.2.2.1, (w.1, w.2.1, w.2.2.2.1, w.2.2.2.2))
                  invFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2.1, p.2.2.2.2)
                  left_inv := fun ⟨_, _, _, _, _⟩ => rfl
                  right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
            · by_cases h2 : t.val < d₂ + n
              · simp only [if_neg h1, if_pos h2]
                exact hpick_w
                  { toFun := fun w => (w.2.2.2.1, (w.1, w.2.1, w.2.2.1, w.2.2.2.2))
                    invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.1, p.2.2.2.2)
                    left_inv := fun ⟨_, _, _, _, _⟩ => rfl
                    right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
              · simp only [if_neg h1, if_neg h2]
                exact hpick_w
                  { toFun := fun w => (w.2.2.2.2, (w.1, w.2.1, w.2.2.1, w.2.2.2.1))
                    invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1)
                    left_inv := fun ⟨_, _, _, _, _⟩ => rfl
                    right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
          rw [← hmarg2]
          unfold ProbDist.map
          dsimp only
          trans (∑ x₂ : X₂, ∑ w : Wgen, if x2of w = x₂ then Pgen.pmf w * mutualInfo ((Wslice x₂).joint (phaseMarginal hM₁ enc₁ j)) else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_eq_single (x2of w)]
            · simp
            · intro x₂ _ hx; simp [Ne.symm hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  -- Combine with Fano
  have hlog_nonneg : 0 ≤ log2 (M₁ : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₁)) (Real.log_pos (by norm_num)).le
  have h1 : (1 - estErrorProb R₁ g₁) * log2 (M₁ : ℝ) - 1 ≤ mutualInfo R₁ := by
    unfold condEntropy at hfano
    unfold mutualInfo
    rw [hHR₁]
    simp only [Fintype.card_fin] at hfano
    linarith
  have h2 : (1 - informedBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂) * log2 (M₁ : ℝ) ≤
      (1 - estErrorProb R₁ g₁) * log2 (M₁ : ℝ) := by
    nlinarith
  linarith

/-- Subadditivity of conditional entropy: `H(X^B | Y) ≤ ∑ blk : Fin B, H(X_blk | Y)`. -/
lemma condEntropy_fin_le_sum {α β : Type*} [Fintype α] [Fintype β] :
    ∀ (B : ℕ) (P : ProbDist ((Fin B → α) × β)),
      condEntropy P ≤ ∑ blk : Fin B, condEntropy (P.map (fun xy => (xy.1 blk, xy.2)))
  | 0, P => by
    unfold condEntropy
    have h1 : shannonEntropy P = shannonEntropy P.snd := by
      let e : ((Fin 0 → α) × β) ≃ β :=
        { toFun := Prod.snd
          invFun := fun b => (Fin.elim0, b)
          left_inv := fun ⟨f, b⟩ => Prod.ext (by ext i; exact Fin.elim0 i) rfl
          right_inv := fun _ => rfl }
      have hmap : P.map e = P.snd := probDist_map_snd P
      rw [← hmap, shannonEntropy_map_equiv e]
    simp [h1]
  | B + 1, P => by
    let P3 : ProbDist (α × (Fin B → α) × β) := P.map (fun xy => (xy.1 0, fun i => xy.1 i.succ, xy.2))
    have hcmi : 0 ≤ condMutualInfo P3 := condMutualInfo_nonneg P3
    have hP3_ent : shannonEntropy P3 = shannonEntropy P := by
      let e : ((Fin (B + 1) → α) × β) ≃ (α × (Fin B → α) × β) :=
        { toFun := fun xy => (xy.1 0, fun i => xy.1 i.succ, xy.2)
          invFun := fun t => (Fin.cons t.1 t.2.1, t.2.2)
          left_inv := fun ⟨f, b⟩ => Prod.ext (by ext i; refine Fin.cases ?_ ?_ i <;> simp) rfl
          right_inv := fun ⟨a, g, b⟩ => by simp }
      exact shannonEntropy_map_equiv e P
    have hxz : P3.map (fun t => (t.1, t.2.2)) = P.map (fun xy => (xy.1 0, xy.2)) := by
      rw [map_comp_eq]; rfl
    have hyz : P3.map (fun t => (t.2.1, t.2.2)) = P.map (fun xy => (fun i : Fin B => xy.1 i.succ, xy.2)) := by
      rw [map_comp_eq]; rfl
    have hz : P3.map (fun t => t.2.2) = P.snd := by
      rw [map_comp_eq]; exact probDist_map_snd P
    have htail_snd : (P.map (fun xy => (fun i : Fin B => xy.1 i.succ, xy.2))).snd = P.snd := by
      rw [← probDist_map_snd, map_comp_eq]; exact probDist_map_snd P
    have hhead_snd : (P.map (fun xy => (xy.1 0, xy.2))).snd = P.snd := by
      rw [← probDist_map_snd, map_comp_eq]; exact probDist_map_snd P
    have ih := condEntropy_fin_le_sum B (P.map (fun xy => (fun i : Fin B => xy.1 i.succ, xy.2)))
    have hmap_i : ∀ i : Fin B,
        (P.map (fun xy => (fun j : Fin B => xy.1 j.succ, xy.2))).map (fun xy => (xy.1 i, xy.2)) =
          P.map (fun xy => (xy.1 i.succ, xy.2)) := fun i => by
      rw [map_comp_eq]; rfl
    simp_rw [hmap_i] at ih
    unfold condMutualInfo at hcmi
    rw [hP3_ent, hxz, hyz, hz] at hcmi
    unfold condEntropy at ih ⊢
    rw [htail_snd] at ih
    rw [Fin.sum_univ_succ]
    rw [hhead_snd]
    linarith

/-- Lemma 2 for `S = {1}` (single-block decoder). -/
theorem lemma2_phase_converse_s1 {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {n d M₁ M₂ : ℕ} (hd : d < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (dec : (Fin (n + d) → Y) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) :
    let pe := asyncMacBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂
    let p₁ := phaseMarginal hM₁ enc₁
    let p₂ := phaseMarginal hM₂ enc₂
    (1 - pe) * log2 (M₁ : ℝ) - 1 ≤
      ∑ j : Fin n, macF_S W .s1 (p₁ j)
        (p₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) :=
  lemma2_phase_converse_s1_informed W hd hM₁ hM₂ enc₁ enc₂ (fun _ _ _ _ y => dec y) d₁ d₂ hd₁ hd₂

/-- Lemma 2 for `S = {2}` with an informed decoder. -/
theorem lemma2_phase_converse_s2_informed {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {n d M₁ M₂ : ℕ} (hd : d < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (dec : Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → (Fin (n + d) → Y) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) :
    let pe := informedBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂
    let p₁ := phaseMarginal hM₁ enc₁
    let p₂ := phaseMarginal hM₂ enc₂
    (1 - pe) * log2 (M₂ : ℝ) - 1 ≤
      ∑ j : Fin n, macF_S W .s2 (p₁ j)
        (p₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) := by
  let Wswap : MACChannel X₂ X₁ Y :=
    { trans := fun x y => W.trans (x.2, x.1) y
      nonneg := fun x y => W.nonneg (x.2, x.1) y
      sum_one := fun x => W.sum_one (x.2, x.1) }
  let decSwap : Fin M₂ → Fin M₂ → Fin M₁ → Fin M₁ → (Fin (n + d) → Y) → Fin M₂ × Fin M₁ :=
    fun m₂p m₂n m₁p m₁n y => (dec m₁p m₁n m₂p m₂n y).swap
  have h2 := lemma2_phase_converse_s1_informed Wswap hd hM₂ hM₁ enc₂ enc₁ decSwap d₂ d₁ hd₂ hd₁
  dsimp only at h2 ⊢
  have herr_eq : informedBlockError Wswap hd enc₂ enc₁ decSwap d₂ d₁ hd₂ hd₁ =
      informedBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ := by
    classical
    unfold informedBlockError
    have hne1 : ¬ (M₁ = 0 ∨ M₂ = 0) := by omega
    have hne2 : ¬ (M₂ = 0 ∨ M₁ = 0) := by omega
    simp only [hne1, hne2, ↓reduceIte, Nat.mul_comm M₂ M₁]
    congr 1
    -- Swap the 3-fold sums over Fin M₂ and Fin M₁
    have hswap3 : ∀ (f : Fin M₁ → Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → Fin M₂ → ℝ),
        (∑ m₂p, ∑ m₂c, ∑ m₂n, ∑ m₁p, ∑ m₁c, ∑ m₁n, f m₁p m₁c m₁n m₂p m₂c m₂n) =
        (∑ m₁p, ∑ m₁c, ∑ m₁n, ∑ m₂p, ∑ m₂c, ∑ m₂n, f m₁p m₁c m₁n m₂p m₂c m₂n) := by
      intro f
      have h1 : ∀ a b, (∑ m₂n, ∑ m₁p, ∑ m₁c, ∑ m₁n, f m₁p m₁c m₁n a b m₂n) =
          ∑ m₁p, ∑ m₁c, ∑ m₁n, ∑ m₂n, f m₁p m₁c m₁n a b m₂n := fun a b => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ a, (∑ m₂c, ∑ m₁p, ∑ m₁c, ∑ m₁n, ∑ m₂n, f m₁p m₁c m₁n a m₂c m₂n) =
          ∑ m₁p, ∑ m₁c, ∑ m₁n, ∑ m₂c, ∑ m₂n, f m₁p m₁c m₁n a m₂c m₂n := fun a => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap3 (fun m₁p m₁c m₁n m₂p m₂c m₂n =>
      ∑ y : Fin (n + d) → Y,
        if decSwap m₂p m₂n m₁p m₁n y ≠ (m₂c, m₁c) then
          (Wswap.power (n + d)).trans
            (fun i => (shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ i,
                       shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ i)) y
        else 0)]
    refine Finset.sum_congr rfl fun m₁p _ => Finset.sum_congr rfl fun m₁c _ =>
      Finset.sum_congr rfl fun m₁n _ => Finset.sum_congr rfl fun m₂p _ =>
      Finset.sum_congr rfl fun m₂c _ => Finset.sum_congr rfl fun m₂n _ =>
      Finset.sum_congr rfl fun y _ => ?_
    have hiff : decSwap m₂p m₂n m₁p m₁n y ≠ (m₂c, m₁c) ↔ dec m₁p m₁n m₂p m₂n y ≠ (m₁c, m₂c) := by
      dsimp only [decSwap]; constructor <;> intro h heq <;> apply h
      · rw [heq]; rfl
      · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    simp [Wswap, DMC.power, hiff]
  have hfs_eq : ∀ p₁ p₂, macF_S Wswap .s1 p₂ p₁ = macF_S W .s2 p₁ p₂ := by
    intro p₁ p₂
    dsimp only [macF_S]
    congr 1
    classical
    unfold ProbDist.map DMC.joint ProbDist.prod Wswap
    congr; funext ⟨a₂, b, a₁⟩; dsimp only
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single a₂]
            · rw [Finset.sum_eq_single b]
              · simp only [↓reduceIte]; ring
              · intro b' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a₂' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a₁' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a₁' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a₂' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [herr_eq] at h2
  simp_rw [hfs_eq] at h2
  -- Reindex `k = (j + d₁ + n - d₂) % n` ↔ `j = (k + d₂ + n - d₁) % n`
  have hreindex :
      ∑ k : Fin n, macF_S W .s2
        (phaseMarginal hM₁ enc₁ ⟨(k.val + d₂ + n - d₁) % n, Nat.mod_lt _ (by omega)⟩)
        (phaseMarginal hM₂ enc₂ k) =
      ∑ j : Fin n, macF_S W .s2
        (phaseMarginal hM₁ enc₁ j)
        (phaseMarginal hM₂ enc₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) := by
    let e : Fin n ≃ Fin n :=
      { toFun := fun j => ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun k => ⟨(k.val + d₂ + n - d₁) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun j => by
          apply Fin.ext; dsimp only
          have h1 : (j.val + d₁ + n - d₂) % n + d₂ + n - d₁ ≡ j.val + d₁ + n - d₂ + d₂ + n - d₁ [MOD n] := by
            have hmod := Nat.mod_modEq (j.val + d₁ + n - d₂) n
            have hle : d₁ ≤ (j.val + d₁ + n - d₂) % n + d₂ + n := by omega
            have hle2 : d₁ ≤ j.val + d₁ + n - d₂ + d₂ + n := by omega
            have hadd : (j.val + d₁ + n - d₂) % n + d₂ + n ≡ j.val + d₁ + n - d₂ + d₂ + n [MOD n] :=
              (hmod.add_right d₂).add_right n
            exact Nat.ModEq.add_right_cancel' d₁ (by rwa [Nat.sub_add_cancel hle, Nat.sub_add_cancel hle2])
          have h2 : j.val + d₁ + n - d₂ + d₂ + n - d₁ = j.val + n * 2 := by omega
          rw [Nat.ModEq] at h1
          rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
        right_inv := fun k => by
          apply Fin.ext; dsimp only
          have h1 : (k.val + d₂ + n - d₁) % n + d₁ + n - d₂ ≡ k.val + d₂ + n - d₁ + d₁ + n - d₂ [MOD n] := by
            have hmod := Nat.mod_modEq (k.val + d₂ + n - d₁) n
            have hle : d₂ ≤ (k.val + d₂ + n - d₁) % n + d₁ + n := by omega
            have hle2 : d₂ ≤ k.val + d₂ + n - d₁ + d₁ + n := by omega
            have hadd : (k.val + d₂ + n - d₁) % n + d₁ + n ≡ k.val + d₂ + n - d₁ + d₁ + n [MOD n] :=
              (hmod.add_right d₁).add_right n
            exact Nat.ModEq.add_right_cancel' d₂ (by rwa [Nat.sub_add_cancel hle, Nat.sub_add_cancel hle2])
          have h2 : k.val + d₂ + n - d₁ + d₁ + n - d₂ = k.val + n * 2 := by omega
          rw [Nat.ModEq] at h1
          rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt] }
    rw [← Fintype.sum_equiv e (fun j => macF_S W .s2 (phaseMarginal hM₁ enc₁ j)
        (phaseMarginal hM₂ enc₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩))
      (fun k => macF_S W .s2 (phaseMarginal hM₁ enc₁ ⟨(k.val + d₂ + n - d₁) % n, Nat.mod_lt _ (by omega)⟩)
        (phaseMarginal hM₂ enc₂ k)) (fun j => by
        dsimp only [e]
        exact congrArg (fun a => macF_S W .s2 (phaseMarginal hM₁ enc₁ a)
          (phaseMarginal hM₂ enc₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩)) (e.left_inv j).symm)]
  linarith

/-- Lemma 2 for `S = {2}` (single-block decoder). -/
theorem lemma2_phase_converse_s2 {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {n d M₁ M₂ : ℕ} (hd : d < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (dec : (Fin (n + d) → Y) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) :
    let pe := asyncMacBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂
    let p₁ := phaseMarginal hM₁ enc₁
    let p₂ := phaseMarginal hM₂ enc₂
    (1 - pe) * log2 (M₂ : ℝ) - 1 ≤
      ∑ j : Fin n, macF_S W .s2 (p₁ j)
        (p₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) :=
  lemma2_phase_converse_s2_informed W hd hM₁ hM₂ enc₁ enc₂ (fun _ _ _ _ y => dec y) d₁ d₂ hd₁ hd₂

/-- Helper: if `B * A ≤ B * C + D` for every `B ≥ 1`, then `A ≤ C`. -/
lemma le_of_mul_le_mul_add_const {A C D : ℝ} (h : ∀ B : ℕ, 1 ≤ B → (B : ℝ) * A ≤ (B : ℝ) * C + D) :
    A ≤ C := by
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < A - C := sub_pos.mpr hlt
  obtain ⟨B, hB⟩ := exists_nat_gt (max 1 (D / (A - C)))
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB
    exact_mod_cast this.le
  have hBD : D / (A - C) < (B : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB
  have hmul : D < (B : ℝ) * (A - C) := (div_lt_iff₀ hpos).mp hBD
  have hle := h B hB1
  linarith

set_option maxHeartbeats 800000 in
/-- Sum-rate bound (`S = {1, 2}`) for multi-block informed decoders (and hence single-block decoders). -/
theorem lemma2_phase_converse_s12_multi {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {n d M₁ M₂ : ℕ} (hd : d < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) (ε : ℝ)
    (hdec : ∀ (B : ℕ) (_ : 1 ≤ B),
      ∃ dec : Fin B → Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ →
          (Fin (B * n + d) → Y) → Fin M₁ × Fin M₂,
        ∀ blk : Fin B,
          multiBlockInformedAvgError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ blk ≤ ε) :
    let p₁ := phaseMarginal hM₁ enc₁
    let p₂ := phaseMarginal hM₂ enc₂
    (1 - ε) * (log2 (M₁ : ℝ) + log2 (M₂ : ℝ)) - 1 ≤
      ∑ j : Fin n, macF_S W .s12 (p₁ j)
        (p₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) := by
  classical
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  apply le_of_mul_le_mul_add_const (D := (d : ℝ) * log2 (Fintype.card Y : ℝ))
  intro B hB
  obtain ⟨dec, hdec_err⟩ := hdec B hB
  -- Joint distribution over `(M_bdry, M_inner, Y^{Bn+d})`
  let Bdry := Fin M₁ × Fin M₁ × Fin M₂ × Fin M₂
  let Inner := Fin B → Fin M₁ × Fin M₂
  haveI : Nonempty Bdry := ⟨(⟨0, hM₁⟩, ⟨0, hM₁⟩, ⟨0, hM₂⟩, ⟨0, hM₂⟩)⟩
  haveI : Nonempty Inner := ⟨fun _ => (⟨0, hM₁⟩, ⟨0, hM₂⟩)⟩
  let Pbdry : ProbDist Bdry := ProbDist.uniform
  let Pinner : ProbDist Inner := ProbDist.uniform
  let encAll : Bdry × Inner → Fin (B * n + d) → X₁ × X₂ := fun bm t =>
    (multiBlockSym hd enc₁ bm.1.1 (fun b => (bm.2 b).1) bm.1.2.1 d₁ hd₁ t,
     multiBlockSym hd enc₂ bm.1.2.2.1 (fun b => (bm.2 b).2) bm.1.2.2.2 d₂ hd₂ t)
  let Pfull : ProbDist ((Bdry × Inner) × (Fin (B * n + d) → Y)) :=
    (dmcPre (W.power (B * n + d)) encAll).joint (Pbdry.prod Pinner)
  -- Per-block Fano on `(Inner blk, (Y, Bdry))`
  let P_IYB : ProbDist (Inner × ((Fin (B * n + d) → Y) × Bdry)) :=
    Pfull.map (fun t => (t.1.2, (t.2, t.1.1)))
  have hfano_blk : ∀ blk : Fin B,
      (1 - ε) * (log2 (M₁ : ℝ) + log2 (M₂ : ℝ)) - 1 ≤
        log2 ((M₁ * M₂ : ℕ) : ℝ) - condEntropy (P_IYB.map (fun xy => (xy.1 blk, xy.2))) := by
    intro blk
    let Qblk := P_IYB.map (fun xy => (xy.1 blk, xy.2))
    let gblk : (Fin (B * n + d) → Y) × Bdry → Fin M₁ × Fin M₂ :=
      fun yb => dec blk yb.2.1 yb.2.2.1 yb.2.2.2.1 yb.2.2.2.2 yb.1
    have hf := fano_inequality_card Qblk gblk
    have hbin : binaryEntropy (estErrorProb Qblk gblk) ≤ 1 :=
      InfoTheory.Known.binaryEntropy_le_one (estErrorProb_nonneg Qblk gblk) (estErrorProb_le_one Qblk gblk)
    have herr : estErrorProb Qblk gblk =
        multiBlockInformedAvgError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ blk := by
      -- Both are exact averages over uniform `(m₁p, m₁s, m₁n, m₂p, m₂s, m₂n)` and `y`
      unfold estErrorProb Qblk P_IYB multiBlockInformedAvgError
      have hne : ¬ (M₁ = 0 ∨ M₂ = 0) := by omega
      simp only [hne, ↓reduceIte]
      rw [map_comp_eq]
      -- Push sum over `Qblk` back to `Pfull`
      have hpush : ∀ (f : (Fin M₁ × Fin M₂) × ((Fin (B * n + d) → Y) × Bdry) → ℝ),
          ∑ z, (Pfull.map (fun t => (t.1.2 blk, (t.2, t.1.1)))).pmf z * f z =
          ∑ t, Pfull.pmf t * f (t.1.2 blk, (t.2, t.1.1)) := by
        intro f
        unfold ProbDist.map; dsimp only
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single (t.1.2 blk, (t.2, t.1.1))]
        · simp
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrewrite : ∑ xy : (Fin M₁ × Fin M₂) × ((Fin (B * n + d) → Y) × Bdry),
          (if gblk xy.2 ≠ xy.1 then (Pfull.map (fun t => (t.1.2 blk, (t.2, t.1.1)))).pmf xy else 0) =
          ∑ t : (Bdry × Inner) × (Fin (B * n + d) → Y),
            if gblk (t.2, t.1.1) ≠ t.1.2 blk then Pfull.pmf t else 0 := by
        have := hpush (fun xy => if gblk xy.2 ≠ xy.1 then (1 : ℝ) else 0)
        simpa [mul_ite, mul_one, mul_zero] using this
      refine ((Finset.sum_congr rfl fun ab _ => by by_cases h : gblk ab.2 ≠ ab.1 <;> simp [h]; rfl).trans hrewrite).trans ?_
      -- Reindex `Bdry × Inner` directly to `Fin M₁ × (Fin B → Fin M₁) × Fin M₁ × Fin M₂ × (Fin B → Fin M₂) × Fin M₂`!
      let eAll : (Bdry × Inner) ≃
          Fin M₁ × (Fin B → Fin M₁) × Fin M₁ × Fin M₂ × (Fin B → Fin M₂) × Fin M₂ :=
        { toFun := fun bm => (bm.1.1, fun b => (bm.2 b).1, bm.1.2.1,
                              bm.1.2.2.1, fun b => (bm.2 b).2, bm.1.2.2.2)
          invFun := fun q => ((q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.2),
                              fun b => (q.2.1 b, q.2.2.2.2.1 b))
          left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
      rw [Fintype.sum_prod_type]
      have hcard_eq : ((1 : ℝ) / ((Fintype.card Bdry : ℝ) * (Fintype.card Inner : ℝ))) =
          (1 : ℝ) / (((M₁ * M₂ : ℕ) ^ (B + 2) : ℕ) : ℝ) := by
        simp only [Bdry, Inner, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, Finset.card_univ, Nat.cast_mul, Nat.cast_pow]
        ring
      have hpmf_t : ∀ (bm : Bdry × Inner) (y : Fin (B * n + d) → Y),
          Pfull.pmf (bm, y) =
            ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ (B + 2) : ℕ) : ℝ)) *
              (W.power (B * n + d)).trans (encAll bm) y := by
        intro bm y
        dsimp only [Pfull, dmcPre, DMC.joint, ProbDist.prod, Pbdry, Pinner, ProbDist.uniform]
        rw [show (1 : ℝ) / (Fintype.card Bdry : ℝ) * ((1 : ℝ) / (Fintype.card Inner : ℝ)) =
            (1 : ℝ) / ((Fintype.card Bdry : ℝ) * (Fintype.card Inner : ℝ)) by ring, hcard_eq]
      have hbody : (∑ bm : Bdry × Inner, ∑ y : Fin (B * n + d) → Y,
            if gblk (y, bm.1) ≠ bm.2 blk then Pfull.pmf (bm, y) else 0) =
          ∑ q : Fin M₁ × (Fin B → Fin M₁) × Fin M₁ × Fin M₂ × (Fin B → Fin M₂) × Fin M₂,
            ∑ y : Fin (B * n + d) → Y,
              if dec blk q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.2 y ≠ (q.2.1 blk, q.2.2.2.2.1 blk) then
                ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ (B + 2) : ℕ) : ℝ)) *
                  (W.power (B * n + d)).trans
                    (fun t => (multiBlockSym hd enc₁ q.1 q.2.1 q.2.2.1 d₁ hd₁ t,
                               multiBlockSym hd enc₂ q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 d₂ hd₂ t)) y
              else 0 :=
        Fintype.sum_equiv eAll _ _ (fun bm => Finset.sum_congr rfl fun y _ => by
          dsimp only [eAll, Equiv.coe_fn_mk, gblk]
          by_cases h : dec blk bm.1.1 bm.1.2.1 bm.1.2.2.1 bm.1.2.2.2 y ≠ ((bm.2 blk).1, (bm.2 blk).2)
          · rw [if_pos h, if_pos h, hpmf_t]
          · rw [if_neg h, if_neg h])
      rw [hbody, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁p _ => Finset.sum_congr rfl fun m₁s _ =>
        Finset.sum_congr rfl fun m₁n _ => Finset.sum_congr rfl fun m₂p _ =>
        Finset.sum_congr rfl fun m₂s _ => Finset.sum_congr rfl fun m₂n _ =>
        Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have hpe : estErrorProb Qblk gblk ≤ ε := herr ▸ hdec_err blk
    have hlog_eq : log2 ((M₁ * M₂ : ℕ) : ℝ) = log2 (M₁ : ℝ) + log2 (M₂ : ℝ) := by
      rw [Nat.cast_mul, log2_mul_pos (Nat.cast_pos.mpr hM₁) (Nat.cast_pos.mpr hM₂)]
    have hlog_nn : 0 ≤ log2 ((M₁ * M₂ : ℕ) : ℝ) := by
      unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.mul_pos hM₁ hM₂))
        (Real.log_pos (by norm_num)).le
    simp only [Fintype.card_prod, Fintype.card_fin] at hf
    rw [← hlog_eq]
    nlinarith
  -- Sum per-block Fano over `blk : Fin B` and apply `condEntropy_fin_le_sum`
  have hsum_fano : (B : ℝ) * ((1 - ε) * (log2 (M₁ : ℝ) + log2 (M₂ : ℝ)) - 1) ≤
      (B : ℝ) * log2 ((M₁ * M₂ : ℕ) : ℝ) - condEntropy P_IYB := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun (blk : Fin B) _ => hfano_blk blk
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib] at h1
    have hsub := condEntropy_fin_le_sum B P_IYB
    linarith
  -- `B * log2(M₁ * M₂) - H(Inner | Y, Bdry) = I(Inner; Y, Bdry) ≤ I((Bdry, Inner); Y)`
  have hHinner : shannonEntropy P_IYB.fst = (B : ℝ) * log2 ((M₁ * M₂ : ℕ) : ℝ) := by
    have hfst : P_IYB.fst = Pinner := by
      rw [← probDist_map_fst, map_comp_eq]
      change Pfull.map (Prod.snd ∘ Prod.fst) = Pinner
      rw [← map_comp_eq, probDist_map_fst, dmc_joint_fst, probDist_map_snd, probDist_prod_snd]
    rw [hfst]
    have hcard : shannonEntropy Pinner = log2 (Fintype.card Inner : ℝ) :=
      (shannonEntropy_eq_log2_card_iff Pinner).mpr rfl
    rw [hcard]
    simp only [Inner, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Nat.cast_pow, log2, Real.log_pow]
    ring
  have hmi_le_full : (B : ℝ) * log2 ((M₁ * M₂ : ℕ) : ℝ) - condEntropy P_IYB ≤
      mutualInfo Pfull := by
    -- `H(Inner) - (H(Inner, Y, Bdry) - H(Y, Bdry)) = H(Inner) + H(Y, Bdry) - H(Bdry, Inner, Y)`
    -- and `H(Y, Bdry) ≤ H(Y) + H(Bdry)` by `shannonEntropy_subadd`!
    unfold condEntropy mutualInfo
    have hPfull_fst : Pfull.fst = Pbdry.prod Pinner := dmc_joint_fst _ _
    have hHfull_fst : shannonEntropy Pfull.fst = shannonEntropy Pbdry + shannonEntropy Pinner := by
      rw [hPfull_fst, shannonEntropy_prod]
    have hP_IYB_ent : shannonEntropy P_IYB = shannonEntropy Pfull := by
      let e : ((Bdry × Inner) × (Fin (B * n + d) → Y)) ≃ (Inner × ((Fin (B * n + d) → Y) × Bdry)) :=
        { toFun := fun t => (t.1.2, (t.2, t.1.1))
          invFun := fun t => ((t.2.2, t.1), t.2.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      exact shannonEntropy_map_equiv e Pfull
    have hsub_yb := shannonEntropy_subadd P_IYB.snd
    have hyb_fst : P_IYB.snd.fst = Pfull.snd := by
      rw [← probDist_map_fst, ← probDist_map_snd, map_comp_eq, map_comp_eq]
      exact probDist_map_snd Pfull
    have hyb_snd : P_IYB.snd.snd = Pbdry := by
      rw [← probDist_map_snd, ← probDist_map_snd, map_comp_eq, map_comp_eq]
      change Pfull.map (Prod.fst ∘ Prod.fst) = Pbdry
      dsimp only [Pfull]
      rw [← map_comp_eq, probDist_map_fst, probDist_map_fst, dmc_joint_fst, probDist_prod_fst]
    have hPinner_ent : shannonEntropy Pinner = (B : ℝ) * log2 ((M₁ * M₂ : ℕ) : ℝ) := by
      have hfst : P_IYB.fst = Pinner := by
        rw [← probDist_map_fst, map_comp_eq]
        change Pfull.map (Prod.snd ∘ Prod.fst) = Pinner
        rw [← map_comp_eq, probDist_map_fst, dmc_joint_fst, probDist_map_snd, probDist_prod_snd]
      rw [← hfst, hHinner]
    rw [hyb_fst, hyb_snd] at hsub_yb
    rw [hHfull_fst, hP_IYB_ent, hPinner_ent]
    linarith
  -- Single-letterize `mutualInfo Pfull ≤ ∑ t : Fin (B*n+d), I(X_{1,t}, X_{2,t}; Y_t)`
  have hmi_sl : mutualInfo Pfull ≤
      ∑ t : Fin (B * n + d),
        macF_S W .s12
          (phaseMarginal hM₁ enc₁ ⟨(t.val + n - d₁) % n, Nat.mod_lt _ (by omega)⟩)
          (phaseMarginal hM₂ enc₂ ⟨(t.val + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) := by
    dsimp only [Pfull]
    rw [dmcPre_mutualInfo_eq]
    have hpow : W.power (B * n + d) = tvDMC (fun _ : Fin (B * n + d) => W) := rfl
    rw [hpow]
    have hsub := tvDMC_mutualInfo_le_sum (fun _ : Fin (B * n + d) => W) ((Pbdry.prod Pinner).map encAll)
    refine le_trans hsub (le_of_eq (Finset.sum_congr rfl fun t _ => ?_))
    dsimp only [macF_S]
    congr 2
    -- Show coordinate `t` marginal of `(Pbdry.prod Pinner).map encAll` is `p₁^{(t-d₁)} × p₂^{(t-d₂)}`
    rw [map_comp_eq]
    let k₁ : Fin n := ⟨(t.val + n - d₁) % n, Nat.mod_lt _ (by omega)⟩
    let k₂ : Fin n := ⟨(t.val + n - d₂) % n, Nat.mod_lt _ (by omega)⟩
    -- Notice `encAll (b, inn) t` depends on ONE uniform index of Fin M₁ and ONE independent uniform index of Fin M₂!
    let idx₁ : Bdry × Inner → Fin M₁ := fun bm =>
      if h1 : t.val < d₁ then bm.1.1
      else if h2 : t.val < d₁ + B * n then (bm.2 ⟨(t.val - d₁) / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n B]; omega)⟩).1
      else bm.1.2.1
    let idx₂ : Bdry × Inner → Fin M₂ := fun bm =>
      if h1 : t.val < d₂ then bm.1.2.2.1
      else if h2 : t.val < d₂ + B * n then (bm.2 ⟨(t.val - d₂) / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n B]; omega)⟩).2
      else bm.1.2.2.2
    have hcomp : (fun x : Fin (B * n + d) → X₁ × X₂ => x t) ∘ encAll =
        (fun m : Fin M₁ × Fin M₂ => (enc₁ m.1 k₁, enc₂ m.2 k₂)) ∘ (fun bm => (idx₁ bm, idx₂ bm)) := by
      funext bm
      simp only [Function.comp_apply, encAll, idx₁, idx₂]
      rw [multiBlockSym_coord_eq hd enc₁ _ _ _ d₁ hd₁ t,
          multiBlockSym_coord_eq hd enc₂ _ _ _ d₂ hd₂ t]
      split_ifs <;> rfl
    rw [hcomp, ← map_comp_eq]
    have hpair_unif : (Pbdry.prod Pinner).map (fun bm => (idx₁ bm, idx₂ bm)) =
        (ProbDist.uniform (α := Fin M₁)).prod (ProbDist.uniform (α := Fin M₂)) := by
      -- Since `idx₁` reads a Fin M₁ coordinate and `idx₂` reads a Fin M₂ coordinate of a uniform product,
      -- each fiber `(m₁, m₂)` has the exact same cardinality `|Bdry × Inner| / (M₁ * M₂)`!
      unfold ProbDist.map ProbDist.prod Pbdry Pinner ProbDist.uniform
      congr; funext ⟨m₁, m₂⟩; dsimp only
      -- Use a bijection `(Bdry × Inner) ≃ (Fin M₁ × Fin M₂) × Rest` where `(idx₁, idx₂)` is `Prod.fst`!
      -- Even simpler: factor `(Bdry × Inner)` as `(Fin M₁ × Fin M₁ × (Fin B → Fin M₁)) × (Fin M₂ × Fin M₂ × (Fin B → Fin M₂))`!
      let eSplit : (Bdry × Inner) ≃
          (Fin M₁ × Fin M₁ × (Fin B → Fin M₁)) × (Fin M₂ × Fin M₂ × (Fin B → Fin M₂)) :=
        { toFun := fun bm => ((bm.1.1, bm.1.2.1, fun b => (bm.2 b).1),
                              (bm.1.2.2.1, bm.1.2.2.2, fun b => (bm.2 b).2))
          invFun := fun pq => ((pq.1.1, pq.1.2.1, pq.2.1, pq.2.2.1),
                               fun b => (pq.1.2.2 b, pq.2.2.2 b))
          left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
      let pick₁ : Fin M₁ × Fin M₁ × (Fin B → Fin M₁) → Fin M₁ := fun u =>
        if h1 : t.val < d₁ then u.1
        else if h2 : t.val < d₁ + B * n then u.2.2 ⟨(t.val - d₁) / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n B]; omega)⟩
        else u.2.1
      let pick₂ : Fin M₂ × Fin M₂ × (Fin B → Fin M₂) → Fin M₂ := fun v =>
        if h1 : t.val < d₂ then v.1
        else if h2 : t.val < d₂ + B * n then v.2.2 ⟨(t.val - d₂) / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n B]; omega)⟩
        else v.2.1
      have hsum_eq :
          (∑ bm : Bdry × Inner, if (idx₁ bm, idx₂ bm) = (m₁, m₂) then
              (1 : ℝ) / (Fintype.card Bdry : ℝ) * ((1 : ℝ) / (Fintype.card Inner : ℝ)) else 0) =
          (∑ u : Fin M₁ × Fin M₁ × (Fin B → Fin M₁),
            if pick₁ u = m₁ then (1 : ℝ) / (Fintype.card (Fin M₁ × Fin M₁ × (Fin B → Fin M₁)) : ℝ) else 0) *
          (∑ v : Fin M₂ × Fin M₂ × (Fin B → Fin M₂),
            if pick₂ v = m₂ then (1 : ℝ) / (Fintype.card (Fin M₂ × Fin M₂ × (Fin B → Fin M₂)) : ℝ) else 0) := by
        rw [Fintype.sum_equiv eSplit _ (fun pq =>
          if (pick₁ pq.1, pick₂ pq.2) = (m₁, m₂) then
            (1 : ℝ) / (Fintype.card Bdry : ℝ) * ((1 : ℝ) / (Fintype.card Inner : ℝ)) else 0)
          (fun bm => by
            have h1 : idx₁ bm = pick₁ (eSplit bm).1 := by dsimp [idx₁, pick₁, eSplit]
            have h2 : idx₂ bm = pick₂ (eSplit bm).2 := by dsimp [idx₂, pick₂, eSplit]
            rw [h1, h2])]
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hcards : (Fintype.card Bdry : ℝ) * (Fintype.card Inner : ℝ) =
            (Fintype.card (Fin M₁ × Fin M₁ × (Fin B → Fin M₁)) : ℝ) *
            (Fintype.card (Fin M₂ × Fin M₂ × (Fin B → Fin M₂)) : ℝ) := by
          simp only [Bdry, Inner, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, Finset.card_univ, Nat.cast_mul, Nat.cast_pow]
          ring
        by_cases h1 : pick₁ u = m₁ <;> by_cases h2 : pick₂ v = m₂
        · simp only [h1, h2, and_self, ↓reduceIte, Prod.mk.injEq]
          rw [one_div_mul_one_div, one_div_mul_one_div, hcards]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      -- For any `pick` reading one coordinate of `Fin M × Fin M × (Fin B → Fin M)`, the uniform probability of `m` is `1/M`!
      have hpick : ∀ {M : ℕ} (hM : 0 < M) (sel : Fin M × Fin M × (Fin B → Fin M) → Fin M)
          (hsel : sel = (fun u => u.1) ∨ sel = (fun u => u.2.1) ∨ ∃ b0 : Fin B, sel = (fun u => u.2.2 b0))
          (m : Fin M),
          (∑ u : Fin M × Fin M × (Fin B → Fin M),
            if sel u = m then (1 : ℝ) / (Fintype.card (Fin M × Fin M × (Fin B → Fin M)) : ℝ) else 0) =
          (1 : ℝ) / (M : ℝ) := by
        intro M hM sel hsel m
        have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcard : (Fintype.card (Fin M × Fin M × (Fin B → Fin M)) : ℝ) = (M : ℝ) * (M : ℝ) * (M : ℝ) ^ B := by
          simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, mul_assoc]
        rcases hsel with rfl | rfl | ⟨b0, rfl⟩
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
          · simp [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
            field_simp [hM']
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          have hinner : ∀ a : Fin M, (∑ b : Fin M, ∑ f : Fin B → Fin M,
              if b = m then (1 : ℝ) / (Fintype.card (Fin M × Fin M × (Fin B → Fin M)) : ℝ) else 0) =
              (M : ℝ) ^ B / ((M : ℝ) * (M : ℝ) * (M : ℝ) ^ B) := fun _ => by
            rw [Finset.sum_eq_single m]
            · simp [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi, Fintype.card_fin]
              ring
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          have houter : (∑ a : Fin M, ∑ b : Fin M, ∑ f : Fin B → Fin M,
              if b = m then (1 : ℝ) / (Fintype.card (Fin M × Fin M × (Fin B → Fin M)) : ℝ) else 0) =
              ∑ _a : Fin M, (M : ℝ) ^ B / ((M : ℝ) * (M : ℝ) * (M : ℝ) ^ B) :=
            Finset.sum_congr rfl fun a _ => hinner a
          rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hM']
        · -- Coordinate `b0` of `Fin B → Fin M`
          let eCoord : (Fin B → Fin M) ≃ Fin M × ({b : Fin B // b ≠ b0} → Fin M) :=
            { toFun := fun f => (f b0, fun b => f b.1)
              invFun := fun p b => if hb : b = b0 then p.1 else p.2 ⟨b, hb⟩
              left_inv := fun f => by ext b; by_cases hb : b = b0 <;> simp [hb]
              right_inv := fun ⟨x, g⟩ => by
                ext
                · simp
                · rename_i b; simp [b.2] }
          have hcard_rest : (Fintype.card ({b : Fin B // b ≠ b0} → Fin M) : ℝ) * (M : ℝ) = (M : ℝ) ^ B := by
            have h1 : Fintype.card (Fin B → Fin M) = Fintype.card (Fin M × ({b : Fin B // b ≠ b0} → Fin M)) :=
              Fintype.card_congr eCoord
            rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
            have h2 : ((M ^ B : ℕ) : ℝ) = ((M * Fintype.card ({b : Fin B // b ≠ b0} → Fin M) : ℕ) : ℝ) :=
              congrArg Nat.cast h1
            push_cast at h2
            linarith
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          have hinner : ∀ (a b : Fin M),
              (∑ f : Fin B → Fin M, if f b0 = m then
                (1 : ℝ) / (Fintype.card (Fin M × Fin M × (Fin B → Fin M)) : ℝ) else 0) =
              (Fintype.card ({b : Fin B // b ≠ b0} → Fin M) : ℝ) / ((M : ℝ) * (M : ℝ) * (M : ℝ) ^ B) := fun _ _ => by
            rw [Fintype.sum_equiv eCoord (fun f => if f b0 = m then
                (1 : ℝ) / (Fintype.card (Fin M × Fin M × (Fin B → Fin M)) : ℝ) else 0) (fun p => if p.1 = m then
                (1 : ℝ) / (Fintype.card (Fin M × Fin M × (Fin B → Fin M)) : ℝ) else 0) (fun _ => rfl)]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
            · simp [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          have houter : (∑ a : Fin M, ∑ b : Fin M, ∑ f : Fin B → Fin M, if f b0 = m then
                (1 : ℝ) / (Fintype.card (Fin M × Fin M × (Fin B → Fin M)) : ℝ) else 0) =
              ∑ _a : Fin M, ∑ _b : Fin M,
                (Fintype.card ({b : Fin B // b ≠ b0} → Fin M) : ℝ) / ((M : ℝ) * (M : ℝ) * (M : ℝ) ^ B) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hinner a b
          rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hMB : (M : ℝ) ^ B ≠ 0 := pow_ne_zero B hM'
          have hgoal : (M : ℝ) * ((M : ℝ) * ((Fintype.card ({b : Fin B // b ≠ b0} → Fin M) : ℝ) /
              ((M : ℝ) * (M : ℝ) * (M : ℝ) ^ B))) = (1 : ℝ) / (M : ℝ) := by
            field_simp [hM', hMB]
            linarith
          exact hgoal
      have hsel1 : pick₁ = (fun u => u.1) ∨ pick₁ = (fun u => u.2.1) ∨
          ∃ b0 : Fin B, pick₁ = (fun u => u.2.2 b0) := by
        dsimp only [pick₁]
        by_cases h1 : t.val < d₁
        · left; funext u; simp [h1]
        · by_cases h2 : t.val < d₁ + B * n
          · right; right; exact ⟨⟨(t.val - d₁) / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n B]; omega)⟩,
              by funext u; simp [h1, h2]⟩
          · right; left; funext u; simp [h1, h2]
      have hsel2 : pick₂ = (fun v => v.1) ∨ pick₂ = (fun v => v.2.1) ∨
          ∃ b0 : Fin B, pick₂ = (fun v => v.2.2 b0) := by
        dsimp only [pick₂]
        by_cases h1 : t.val < d₂
        · left; funext v; simp [h1]
        · by_cases h2 : t.val < d₂ + B * n
          · right; right; exact ⟨⟨(t.val - d₂) / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n B]; omega)⟩,
              by funext v; simp [h1, h2]⟩
          · right; left; funext v; simp [h1, h2]
      refine (Finset.sum_congr rfl fun bm _ => by by_cases h : (idx₁ bm, idx₂ bm) = (m₁, m₂) <;> simp [h]).trans (hsum_eq.trans ?_)
      rw [hpick hM₁ pick₁ hsel1 m₁, hpick hM₂ pick₂ hsel2 m₂]
      simp [Fintype.card_fin]
    rw [hpair_unif]
    exact probDist_prod_map_prod _ _ (fun m₁ => enc₁ m₁ k₁) (fun m₂ => enc₂ m₂ k₂)
  -- Split `∑_{t < B*n + d}` into `B` full periods of length `n` plus `d` trailing terms `≤ log2 |Y|`
  have hsplit_sum :
      ∑ t : Fin (B * n + d),
        macF_S W .s12
          (phaseMarginal hM₁ enc₁ ⟨(t.val + n - d₁) % n, Nat.mod_lt _ (by omega)⟩)
          (phaseMarginal hM₂ enc₂ ⟨(t.val + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) ≤
      (B : ℝ) * (∑ j : Fin n, macF_S W .s12 (phaseMarginal hM₁ enc₁ j)
          (phaseMarginal hM₂ enc₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩)) +
        (d : ℝ) * log2 (Fintype.card Y : ℝ) := by
    let g : ℕ → ℝ := fun t =>
      macF_S W .s12
        (phaseMarginal hM₁ enc₁ ⟨(t + n - d₁) % n, Nat.mod_lt _ (by omega)⟩)
        (phaseMarginal hM₂ enc₂ ⟨(t + n - d₂) % n, Nat.mod_lt _ (by omega)⟩)
    have hg_per : ∀ k r : ℕ, g (k * n + r) = g r := fun k r => by
      dsimp only [g]
      have h1 : (k * n + r + n - d₁) % n = (r + n - d₁) % n := by
        rw [show k * n + r + n - d₁ = (r + n - d₁) + n * k by rw [Nat.mul_comm n k]; omega,
          Nat.add_mul_mod_self_left]
      have h2 : (k * n + r + n - d₂) % n = (r + n - d₂) % n := by
        rw [show k * n + r + n - d₂ = (r + n - d₂) + n * k by rw [Nat.mul_comm n k]; omega,
          Nat.add_mul_mod_self_left]
      congr 1
      · congr 1; exact Fin.ext h1
      · congr 1; exact Fin.ext h2
    have hg_le : ∀ t : ℕ, g t ≤ log2 (Fintype.card Y : ℝ) := fun t => by
      dsimp only [g, macF_S, mutualInfo]
      let J := W.joint ((phaseMarginal hM₁ enc₁ ⟨(t + n - d₁) % n, Nat.mod_lt _ (by omega)⟩).prod
        (phaseMarginal hM₂ enc₂ ⟨(t + n - d₂) % n, Nat.mod_lt _ (by omega)⟩))
      change shannonEntropy J.fst + shannonEntropy J.snd - shannonEntropy J ≤ log2 (Fintype.card Y : ℝ)
      have hH_snd : shannonEntropy J.snd ≤ log2 (Fintype.card Y : ℝ) :=
        shannonEntropy_le_log2_card J.snd
      have hcond : 0 ≤ shannonEntropy J - shannonEntropy J.fst := by
        have := condEntropy_nonneg (J.map Prod.swap)
        unfold condEntropy at this
        rw [shannonEntropy_swap, snd_map_swap] at this
        exact this
      linarith
    have hsum_add : ∑ t : Fin (B * n + d), g t.val =
        (∑ t : Fin (B * n), g t.val) + (∑ t : Fin d, g (B * n + t.val)) :=
      Fin.sum_univ_add (fun t : Fin (B * n + d) => g t.val)
    have hsum_Bn : ∑ t : Fin (B * n), g t.val = (B : ℝ) * ∑ r : Fin n, g r.val := by
      rw [← Fintype.sum_equiv (finProdFinEquiv (m := B) (n := n)) (fun p => g (p.1.val * n + p.2.val))
          (fun t => g t.val) (fun p => by simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm])]
      rw [Fintype.sum_prod_type]
      simp_rw [hg_per, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_d : ∑ t : Fin d, g (B * n + t.val) ≤ (d : ℝ) * log2 (Fintype.card Y : ℝ) := by
      calc ∑ t : Fin d, g (B * n + t.val)
          ≤ ∑ _t : Fin d, log2 (Fintype.card Y : ℝ) := Finset.sum_le_sum fun t _ => hg_le _
        _ = (d : ℝ) * log2 (Fintype.card Y : ℝ) := by simp
    -- Reindex `r : Fin n` to `j = (r + n - d₁) % n`
    have hsum_per : ∑ r : Fin n, g r.val =
        ∑ j : Fin n, macF_S W .s12 (phaseMarginal hM₁ enc₁ j)
          (phaseMarginal hM₂ enc₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) := by
      let e : Fin n ≃ Fin n :=
        { toFun := fun r => ⟨(r.val + n - d₁) % n, Nat.mod_lt _ (by omega)⟩
          invFun := fun j => ⟨(j.val + d₁) % n, Nat.mod_lt _ (by omega)⟩
          left_inv := fun r => by
            apply Fin.ext; dsimp only
            have h1 : (r.val + n - d₁) % n + d₁ ≡ r.val + n - d₁ + d₁ [MOD n] :=
              (Nat.mod_modEq _ n).add_right d₁
            rw [Nat.ModEq] at h1
            rw [h1, show r.val + n - d₁ + d₁ = r.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
          right_inv := fun j => by
            apply Fin.ext; dsimp only
            have h1 : (j.val + d₁) % n + n - d₁ ≡ j.val + d₁ + n - d₁ [MOD n] := by
              have hadd := (Nat.mod_modEq (j.val + d₁) n).add_right n
              exact Nat.ModEq.add_right_cancel' d₁ (by
                rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)])
            rw [Nat.ModEq] at h1
            rw [h1, show j.val + d₁ + n - d₁ = j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
      rw [Fintype.sum_equiv e (fun r => g r.val)
        (fun j => macF_S W .s12 (phaseMarginal hM₁ enc₁ j)
          (phaseMarginal hM₂ enc₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩)) (fun r => by
        dsimp only [g, e, Equiv.coe_fn_mk]
        congr 1
        congr 1; apply Fin.ext; dsimp only
        have h1 : (r.val + n - d₁) % n + d₁ + n - d₂ ≡ r.val + n - d₁ + d₁ + n - d₂ [MOD n] := by
          have hadd := ((Nat.mod_modEq (r.val + n - d₁) n).add_right d₁).add_right n
          exact Nat.ModEq.add_right_cancel' d₂ (by
            rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)])
        rw [Nat.ModEq] at h1
        rw [h1, show r.val + n - d₁ + d₁ + n - d₂ = (r.val + n - d₂) + n by omega, Nat.add_mod_right])]
    change ∑ t : Fin (B * n + d), g t.val ≤ _
    rw [hsum_add, hsum_Bn, hsum_per]
    linarith
  linarith

/-- Embedding a single-block decoder `dec` into any `B`-block window gives per-block error
    equal to `asyncMacBlockError`. -/
lemma singleBlock_to_multiBlock_error {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {B n d M₁ M₂ : ℕ} (hd : d < n) (hB : 1 ≤ B) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (dec : (Fin (n + d) → Y) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) :
    let mdec : Fin B → Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ →
        (Fin (B * n + d) → Y) → Fin M₁ × Fin M₂ :=
      fun blk _ _ _ _ y => dec (fun t => y ⟨blk.val * n + t.val, by
        have h1 : (blk.val + 1) * n ≤ B * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt blk.isLt)
        rw [Nat.add_mul, one_mul] at h1; omega⟩)
    ∀ blk : Fin B,
      multiBlockInformedAvgError W hd enc₁ enc₂ mdec d₁ d₂ hd₁ hd₂ blk =
        asyncMacBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ := by
  intro mdec blk
  classical
  unfold multiBlockInformedAvgError asyncMacBlockError
  have hne : ¬ (M₁ = 0 ∨ M₂ = 0) := by omega
  simp only [hne, ↓reduceIte]
  -- Marginalize out all `Y` coordinates outside `[blk * n, blk * n + n + d)` and all messages outside `(prev, curr, next)`!
  -- Let `S_blk ⊆ Fin (B*n+d)` be the image of `emb : Fin (n+d) ↪ Fin (B*n+d)`, `t ↦ blk*n + t`.
  let emb : Fin (n + d) → Fin (B * n + d) := fun t =>
    ⟨blk.val * n + t.val, by
      have h1 : (blk.val + 1) * n ≤ B * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt blk.isLt)
      rw [Nat.add_mul, one_mul] at h1; omega⟩
  have hemb_inj : Function.Injective emb := fun a b h => by
    apply Fin.ext; have := congrArg Fin.val h; dsimp only [emb] at this; omega
  let S : Finset (Fin (B * n + d)) := Finset.univ.image emb
  -- For any input sequence `x`, summing `(W.power (B*n+d)).trans x y` over `y` with fixed `y ∘ emb = y_sub`
  -- equals `(W.power (n+d)).trans (x ∘ emb) y_sub`!
  have hy_marg : ∀ (x : Fin (B * n + d) → X₁ × X₂) (mc : Fin M₁ × Fin M₂),
      (∑ y : Fin (B * n + d) → Y, if dec (fun t => y (emb t)) ≠ mc then (W.power (B * n + d)).trans x y else 0) =
      (∑ ys : Fin (n + d) → Y, if dec ys ≠ mc then (W.power (n + d)).trans (fun t => x (emb t)) ys else 0) := by
    intro x mc
    let eY : (Fin (B * n + d) → Y) ≃ (Fin (n + d) → Y) × ({i : Fin (B * n + d) // i ∉ S} → Y) :=
      { toFun := fun y => (fun t => y (emb t), fun i => y i.1)
        invFun := fun p i =>
          if hi : i ∈ S then
            p.1 ⟨i.val - blk.val * n, by
              obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
              have := congrArg Fin.val ht; dsimp only [emb] at this; omega⟩
          else p.2 ⟨i, hi⟩
        left_inv := fun y => by
          ext i; dsimp only; by_cases hi : i ∈ S
          · rw [dif_pos hi]
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
            have hidx : (⟨i.val - blk.val * n, by
              have := congrArg Fin.val ht; dsimp only [emb] at this; omega⟩ : Fin (n + d)) = t := by
              apply Fin.ext; dsimp only; have := congrArg Fin.val ht; dsimp only [emb] at this; omega
            rw [hidx, ht]
          · rw [dif_neg hi]
        right_inv := fun ⟨ys, yr⟩ => by
          ext t
          · dsimp only
            have hmem : emb t ∈ S := Finset.mem_image_of_mem emb (Finset.mem_univ t)
            rw [dif_pos hmem]
            congr 1; apply Fin.ext; dsimp only [emb]; omega
          · dsimp only; rw [dif_neg t.2] }
    rw [Fintype.sum_equiv eY _ (fun p =>
      if dec p.1 ≠ mc then
        (W.power (n + d)).trans (fun t => x (emb t)) p.1 *
          ∏ i : {i : Fin (B * n + d) // i ∉ S}, W.trans (x i.1) (p.2 i)
      else 0) (fun y => by
        dsimp only [eY, Equiv.coe_fn_mk, DMC.power]
        split_ifs with h
        · rw [← Finset.prod_mul_prod_compl S (fun i => W.trans (x i) (y i))]
          congr 1
          · rw [Finset.prod_image (fun a _ b _ h => hemb_inj h)]
          · exact Finset.prod_subtype Sᶜ (fun i => Finset.mem_compl) (fun i => W.trans (x i) (y i))
        · rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ys _ => ?_
    dsimp only
    split_ifs with h
    · rw [← Finset.mul_sum, ← Fintype.prod_sum, Finset.prod_eq_one (fun i _ => W.sum_one (x i.1)), mul_one]
    · simp
  have hy_marg' := hy_marg
  dsimp only [emb] at hy_marg'
  simp only [mdec]
  simp_rw [hy_marg']
  -- Now by `multiBlockSym_subwindow`, the inner sum depends ONLY on the 3 adjacent messages `(prev, curr, next)` of each user!
  -- Biject `(Fin M₁ × (Fin B → Fin M₁) × Fin M₁) ≃ (Fin M₁ × Fin M₁ × Fin M₁) × (Fin (B - 1) → Fin M₁)`!
  -- Actually, even cleaner: index the `B + 2` message slots as `Fin (B + 2) → Fin M` where
  -- `0 = mp`, `1..B = ms`, `B+1 = mn`, and the 3 adjacent slots are `blk, blk + 1, blk + 2`!
  let pack {M : ℕ} : Fin M × (Fin B → Fin M) × Fin M ≃ (Fin (B + 2) → Fin M) :=
    { toFun := fun t i =>
        if h0 : i.val = 0 then t.1
        else if h1 : i.val ≤ B then t.2.1 ⟨i.val - 1, by omega⟩
        else t.2.2
      invFun := fun f => (f ⟨0, by omega⟩, fun b => f ⟨b.val + 1, by omega⟩, f ⟨B + 1, by omega⟩)
      left_inv := fun ⟨mp, ms, mn⟩ => by
        refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
        ext b; simp [show b.val + 1 ≠ 0 by omega, show b.val + 1 ≤ B by omega]
      right_inv := fun f => by
        funext i; dsimp only; by_cases h0 : i.val = 0
        · rw [dif_pos h0]; congr 1; exact Fin.ext h0.symm
        · rw [dif_neg h0]
          by_cases h1 : i.val ≤ B
          · rw [dif_pos h1]; congr 1; apply Fin.ext; dsimp only; omega
          · rw [dif_neg h1]; congr 1; apply Fin.ext; dsimp only; omega }
  have hsub_pack1 : ∀ (f : Fin (B + 2) → Fin M₁) (t : Fin (n + d)),
      multiBlockSym hd enc₁ (pack.symm f).1 (pack.symm f).2.1 (pack.symm f).2.2 d₁ hd₁ (emb t) =
        shiftedSym hd enc₁ (f ⟨blk.val, by omega⟩) (f ⟨blk.val + 1, by omega⟩) (f ⟨blk.val + 2, by omega⟩) d₁ hd₁ t := by
    intro f t
    rw [multiBlockSym_subwindow hd enc₁ _ _ _ d₁ hd₁ blk t]
    dsimp only [pack, Equiv.coe_fn_symm_mk]
    have hp : (if h : blk.val = 0 then f ⟨0, by omega⟩ else f ⟨blk.val - 1 + 1, by omega⟩) =
        f ⟨blk.val, by omega⟩ := by
      split_ifs with h0
      · congr 1; exact Fin.ext h0.symm
      · congr 1; apply Fin.ext; dsimp only; omega
    have hn' : (if h : blk.val + 1 < B then f ⟨blk.val + 1 + 1, by omega⟩ else f ⟨B + 1, by omega⟩) =
        f ⟨blk.val + 2, by omega⟩ := by
      split_ifs with h1
      · rfl
      · congr 1; apply Fin.ext; dsimp only; omega
    rw [hp, hn']
  have hsub_pack2 : ∀ (f : Fin (B + 2) → Fin M₂) (t : Fin (n + d)),
      multiBlockSym hd enc₂ (pack.symm f).1 (pack.symm f).2.1 (pack.symm f).2.2 d₂ hd₂ (emb t) =
        shiftedSym hd enc₂ (f ⟨blk.val, by omega⟩) (f ⟨blk.val + 1, by omega⟩) (f ⟨blk.val + 2, by omega⟩) d₂ hd₂ t := by
    intro f t
    rw [multiBlockSym_subwindow hd enc₂ _ _ _ d₂ hd₂ blk t]
    dsimp only [pack, Equiv.coe_fn_symm_mk]
    have hp : (if h : blk.val = 0 then f ⟨0, by omega⟩ else f ⟨blk.val - 1 + 1, by omega⟩) =
        f ⟨blk.val, by omega⟩ := by
      split_ifs with h0
      · congr 1; exact Fin.ext h0.symm
      · congr 1; apply Fin.ext; dsimp only; omega
    have hn' : (if h : blk.val + 1 < B then f ⟨blk.val + 1 + 1, by omega⟩ else f ⟨B + 1, by omega⟩) =
        f ⟨blk.val + 2, by omega⟩ := by
      split_ifs with h1
      · rfl
      · congr 1; apply Fin.ext; dsimp only; omega
    rw [hp, hn']
  -- Split `Fin (B + 2) → Fin M` into the 3 coordinates `{blk, blk+1, blk+2}` and the remaining `B - 1` coordinates
  let T3 : Finset (Fin (B + 2)) := {⟨blk.val, by omega⟩, ⟨blk.val + 1, by omega⟩, ⟨blk.val + 2, by omega⟩}
  have hT3_card : T3.card = 3 := by
    have h01 : (⟨blk.val, by omega⟩ : Fin (B + 2)) ≠ ⟨blk.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have h02 : (⟨blk.val, by omega⟩ : Fin (B + 2)) ≠ ⟨blk.val + 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have h12 : (⟨blk.val + 1, by omega⟩ : Fin (B + 2)) ≠ ⟨blk.val + 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp [T3, h01, h02, h12]
  let splitF {M : ℕ} : (Fin (B + 2) → Fin M) ≃ (Fin M × Fin M × Fin M) × ({i : Fin (B + 2) // i ∉ T3} → Fin M) :=
    { toFun := fun f => ((f ⟨blk.val, by omega⟩, f ⟨blk.val + 1, by omega⟩, f ⟨blk.val + 2, by omega⟩), fun i => f i.1)
      invFun := fun p i =>
        if h0 : i.val = blk.val then p.1.1
        else if h1 : i.val = blk.val + 1 then p.1.2.1
        else if h2 : i.val = blk.val + 2 then p.1.2.2
        else p.2 ⟨i, by simp [T3, Fin.ext_iff, h0, h1, h2]⟩
      left_inv := fun f => by
        funext i; dsimp only; by_cases h0 : i.val = blk.val
        · rw [dif_pos h0]; congr 1; exact Fin.ext h0.symm
        · rw [dif_neg h0]; by_cases h1 : i.val = blk.val + 1
          · rw [dif_pos h1]; congr 1; exact Fin.ext h1.symm
          · rw [dif_neg h1]; by_cases h2 : i.val = blk.val + 2
            · rw [dif_pos h2]; congr 1; exact Fin.ext h2.symm
            · rw [dif_neg h2]
      right_inv := fun ⟨⟨a, b, c⟩, r⟩ => by
        refine Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) (by simp))) ?_
        ext i; dsimp only
        have hi := i.2
        simp only [T3, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
        rw [dif_neg hi.1, dif_neg hi.2.1, dif_neg hi.2.2] }
  have hcard_rest : ∀ M : ℕ, Fintype.card ({i : Fin (B + 2) // i ∉ T3} → Fin M) = M ^ (B - 1) := fun M => by
    have hcompl : Fintype.card {i : Fin (B + 2) // i ∉ T3} = B - 1 := by
      have h1 := Finset.card_compl T3
      rw [Fintype.card_fin, hT3_card] at h1
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hT3_card]
      omega
    simp [Fintype.card_pi, hcompl]
  -- Apply `pack` and `splitF` to both users
  have hsum_users : ∀ (F : (Fin M₁ × Fin M₁ × Fin M₁) → (Fin M₂ × Fin M₂ × Fin M₂) → ℝ),
      (∑ m₁p : Fin M₁, ∑ m₁s : Fin B → Fin M₁, ∑ m₁n : Fin M₁,
        ∑ m₂p : Fin M₂, ∑ m₂s : Fin B → Fin M₂, ∑ m₂n : Fin M₂,
          F (pack (m₁p, m₁s, m₁n) ⟨blk.val, by omega⟩,
             pack (m₁p, m₁s, m₁n) ⟨blk.val + 1, by omega⟩,
             pack (m₁p, m₁s, m₁n) ⟨blk.val + 2, by omega⟩)
            (pack (m₂p, m₂s, m₂n) ⟨blk.val, by omega⟩,
             pack (m₂p, m₂s, m₂n) ⟨blk.val + 1, by omega⟩,
             pack (m₂p, m₂s, m₂n) ⟨blk.val + 2, by omega⟩)) =
      (((M₁ * M₂ : ℕ) ^ (B - 1) : ℕ) : ℝ) *
        ∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
          ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
            F (m₁p, m₁c, m₁n) (m₂p, m₂c, m₂n) := by
    intro F
    have h1 : ∀ (g : (Fin (B + 2) → Fin M₁) → ℝ),
        (∑ m₁p : Fin M₁, ∑ m₁s : Fin B → Fin M₁, ∑ m₁n : Fin M₁, g (pack (m₁p, m₁s, m₁n))) =
        ∑ f₁ : Fin (B + 2) → Fin M₁, g f₁ := fun g => by
      rw [← Fintype.sum_equiv pack (fun t => g (pack t)) g (fun _ => rfl)]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have h2 : ∀ (g : (Fin (B + 2) → Fin M₂) → ℝ),
        (∑ m₂p : Fin M₂, ∑ m₂s : Fin B → Fin M₂, ∑ m₂n : Fin M₂, g (pack (m₂p, m₂s, m₂n))) =
        ∑ f₂ : Fin (B + 2) → Fin M₂, g f₂ := fun g => by
      rw [← Fintype.sum_equiv pack (fun t => g (pack t)) g (fun _ => rfl)]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [h1 (fun f₁ => ∑ m₂p : Fin M₂, ∑ m₂s : Fin B → Fin M₂, ∑ m₂n : Fin M₂,
      F (f₁ ⟨blk.val, by omega⟩, f₁ ⟨blk.val + 1, by omega⟩, f₁ ⟨blk.val + 2, by omega⟩)
        (pack (m₂p, m₂s, m₂n) ⟨blk.val, by omega⟩,
         pack (m₂p, m₂s, m₂n) ⟨blk.val + 1, by omega⟩,
         pack (m₂p, m₂s, m₂n) ⟨blk.val + 2, by omega⟩))]
    have h2' : (∑ f₁ : Fin (B + 2) → Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂s : Fin B → Fin M₂, ∑ m₂n : Fin M₂,
        F (f₁ ⟨blk.val, by omega⟩, f₁ ⟨blk.val + 1, by omega⟩, f₁ ⟨blk.val + 2, by omega⟩)
          (pack (m₂p, m₂s, m₂n) ⟨blk.val, by omega⟩,
           pack (m₂p, m₂s, m₂n) ⟨blk.val + 1, by omega⟩,
           pack (m₂p, m₂s, m₂n) ⟨blk.val + 2, by omega⟩)) =
        ∑ f₁ : Fin (B + 2) → Fin M₁, ∑ f₂ : Fin (B + 2) → Fin M₂,
          F (f₁ ⟨blk.val, by omega⟩, f₁ ⟨blk.val + 1, by omega⟩, f₁ ⟨blk.val + 2, by omega⟩)
            (f₂ ⟨blk.val, by omega⟩, f₂ ⟨blk.val + 1, by omega⟩, f₂ ⟨blk.val + 2, by omega⟩) :=
      Finset.sum_congr rfl fun f₁ _ =>
        h2 (fun f₂ => F (f₁ ⟨blk.val, by omega⟩, f₁ ⟨blk.val + 1, by omega⟩, f₁ ⟨blk.val + 2, by omega⟩)
          (f₂ ⟨blk.val, by omega⟩, f₂ ⟨blk.val + 1, by omega⟩, f₂ ⟨blk.val + 2, by omega⟩))
    rw [h2']
    rw [Fintype.sum_equiv splitF
      (fun f₁ => ∑ f₂ : Fin (B + 2) → Fin M₂,
        F (f₁ ⟨blk.val, by omega⟩, f₁ ⟨blk.val + 1, by omega⟩, f₁ ⟨blk.val + 2, by omega⟩)
          (f₂ ⟨blk.val, by omega⟩, f₂ ⟨blk.val + 1, by omega⟩, f₂ ⟨blk.val + 2, by omega⟩))
      (fun p₁ => ∑ f₂ : Fin (B + 2) → Fin M₂, F p₁.1
        (f₂ ⟨blk.val, by omega⟩, f₂ ⟨blk.val + 1, by omega⟩, f₂ ⟨blk.val + 2, by omega⟩)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p₁ : Fin M₁ × Fin M₁ × Fin M₁,
        (∑ f₂ : Fin (B + 2) → Fin M₂, F p₁
          (f₂ ⟨blk.val, by omega⟩, f₂ ⟨blk.val + 1, by omega⟩, f₂ ⟨blk.val + 2, by omega⟩)) =
        ((M₂ ^ (B - 1) : ℕ) : ℝ) * ∑ p₂ : Fin M₂ × Fin M₂ × Fin M₂, F p₁ p₂ := fun p₁ => by
      rw [Fintype.sum_equiv splitF
        (fun f₂ => F p₁ (f₂ ⟨blk.val, by omega⟩, f₂ ⟨blk.val + 1, by omega⟩, f₂ ⟨blk.val + 2, by omega⟩))
        (fun p₂ => F p₁ p₂.1) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, hcard_rest M₂, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcard_rest M₁, nsmul_eq_mul]
    simp_rw [← Finset.mul_sum, Fintype.sum_prod_type]
    push_cast
    rw [mul_pow]; ring
  -- Rewrite the LHS integrand using `hsub_pack1`, `hsub_pack2`
  have hrew : (∑ m₁p : Fin M₁, ∑ m₁s : Fin B → Fin M₁, ∑ m₁n : Fin M₁,
        ∑ m₂p : Fin M₂, ∑ m₂s : Fin B → Fin M₂, ∑ m₂n : Fin M₂,
          ∑ ys : Fin (n + d) → Y,
            if dec ys ≠ (m₁s blk, m₂s blk) then
              (W.power (n + d)).trans
                (fun t => (multiBlockSym hd enc₁ m₁p m₁s m₁n d₁ hd₁ (emb t),
                           multiBlockSym hd enc₂ m₂p m₂s m₂n d₂ hd₂ (emb t))) ys
            else 0) =
      (∑ m₁p : Fin M₁, ∑ m₁s : Fin B → Fin M₁, ∑ m₁n : Fin M₁,
        ∑ m₂p : Fin M₂, ∑ m₂s : Fin B → Fin M₂, ∑ m₂n : Fin M₂,
          let f₁ := pack (m₁p, m₁s, m₁n)
          let f₂ := pack (m₂p, m₂s, m₂n)
          ∑ ys : Fin (n + d) → Y,
            if dec ys ≠ (f₁ ⟨blk.val + 1, by omega⟩, f₂ ⟨blk.val + 1, by omega⟩) then
              (W.power (n + d)).trans
                (fun t => (shiftedSym hd enc₁ (f₁ ⟨blk.val, by omega⟩) (f₁ ⟨blk.val + 1, by omega⟩) (f₁ ⟨blk.val + 2, by omega⟩) d₁ hd₁ t,
                           shiftedSym hd enc₂ (f₂ ⟨blk.val, by omega⟩) (f₂ ⟨blk.val + 1, by omega⟩) (f₂ ⟨blk.val + 2, by omega⟩) d₂ hd₂ t)) ys
            else 0) := by
    refine Finset.sum_congr rfl fun m₁p _ => Finset.sum_congr rfl fun m₁s _ =>
      Finset.sum_congr rfl fun m₁n _ => Finset.sum_congr rfl fun m₂p _ =>
      Finset.sum_congr rfl fun m₂s _ => Finset.sum_congr rfl fun m₂n _ =>
      Finset.sum_congr rfl fun ys _ => ?_
    have h1 := hsub_pack1 (pack (m₁p, m₁s, m₁n))
    have h2 := hsub_pack2 (pack (m₂p, m₂s, m₂n))
    rw [Equiv.symm_apply_apply] at h1 h2
    have hm1 : pack (m₁p, m₁s, m₁n) ⟨blk.val + 1, by omega⟩ = m₁s blk := by
      dsimp only [pack, Equiv.coe_fn_mk]; rw [dif_neg (by omega), dif_pos (by omega)]
      exact congrArg m₁s (Fin.ext (by dsimp only; omega))
    have hm2 : pack (m₂p, m₂s, m₂n) ⟨blk.val + 1, by omega⟩ = m₂s blk := by
      dsimp only [pack, Equiv.coe_fn_mk]; rw [dif_neg (by omega), dif_pos (by omega)]
      exact congrArg m₂s (Fin.ext (by dsimp only; omega))
    simp_rw [h1, h2, hm1, hm2]
  rw [hrew, hsum_users (fun u₁ u₂ => ∑ ys : Fin (n + d) → Y,
    if dec ys ≠ (u₁.2.1, u₂.2.1) then
      (W.power (n + d)).trans
        (fun t => (shiftedSym hd enc₁ u₁.1 u₁.2.1 u₁.2.2 d₁ hd₁ t,
                   shiftedSym hd enc₂ u₂.1 u₂.2.1 u₂.2.2 d₂ hd₂ t)) ys
    else 0)]
  rw [← mul_assoc]
  congr 1
  have hMpos : ((M₁ * M₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hexp : B + 2 = (B - 1) + 3 := by omega
  push_cast
  rw [hexp, pow_add]
  field_simp [hMpos]

/-- Lemma 2 for `S = {1, 2}`: per-delay sum-rate phase-profile bound. -/
theorem lemma2_phase_converse_s12 {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {n d M₁ M₂ : ℕ} (hd : d < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (dec : (Fin (n + d) → Y) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) :
    let pe := asyncMacBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂
    let p₁ := phaseMarginal hM₁ enc₁
    let p₂ := phaseMarginal hM₂ enc₂
    (1 - pe) * (log2 (M₁ : ℝ) + log2 (M₂ : ℝ)) - 1 ≤
      ∑ j : Fin n, macF_S W .s12 (p₁ j)
        (p₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) :=
  lemma2_phase_converse_s12_multi W hd hM₁ hM₂ enc₁ enc₂ d₁ d₂ hd₁ hd₂ _ (fun B hB =>
    ⟨fun blk _ _ _ _ y => dec (fun t => y ⟨blk.val * n + t.val, by
        have h1 : (blk.val + 1) * n ≤ B * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt blk.isLt)
        rw [Nat.add_mul, one_mul] at h1; omega⟩),
     fun blk => (singleBlock_to_multiBlock_error W hd hB hM₁ hM₂ enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ blk).le⟩)

/-- **Lemma 2 (Per-Delay Phase-Profile Outer Bound):** unified statement for all `∅ ≠ S ⊆ {1, 2}`. -/
theorem lemma2_phase_converse {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {n d M₁ M₂ : ℕ} (hd : d < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (dec : (Fin (n + d) → Y) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) (ε : ℝ)
    (hε : asyncMacBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ ≤ ε) (S : SubsetId) :
    let p₁ := phaseMarginal hM₁ enc₁
    let p₂ := phaseMarginal hM₂ enc₂
    (1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1 ≤
      ∑ j : Fin n, macF_S W S (p₁ j)
        (p₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) := by
  have hlog1 : 0 ≤ log2 (M₁ : ℝ) := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₁)) (Real.log_pos (by norm_num)).le
  have hlog2 : 0 ≤ log2 (M₂ : ℝ) := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₂)) (Real.log_pos (by norm_num)).le
  cases S with
  | s1 =>
    have h := lemma2_phase_converse_s1 W hd hM₁ hM₂ enc₁ enc₂ dec d₁ d₂ hd₁ hd₂
    dsimp only [rateSum] at h ⊢
    nlinarith
  | s2 =>
    have h := lemma2_phase_converse_s2 W hd hM₁ hM₂ enc₁ enc₂ dec d₁ d₂ hd₁ hd₂
    dsimp only [rateSum] at h ⊢
    nlinarith
  | s12 =>
    have h := lemma2_phase_converse_s12 W hd hM₁ hM₂ enc₁ enc₂ dec d₁ d₂ hd₁ hd₂
    dsimp only [rateSum] at h ⊢
    nlinarith

/-- Lemma 2 (informed infinite-window / multi-block form):
    for every `S ∈ {.s1, .s2, .s12}` and any code with informed multi-block error `≤ ε`
    at delay pair `(d₁, d₂) ≤ d` for every `B ≥ 1`,
    `(1 - ε) * rateSum S (log2 M₁) (log2 M₂) - 1 ≤ ∑ j, macF_S W S (p₁ j) (p₂ ((j + d₁ - d₂) mod n))`. -/
theorem lemma2_phase_converse_inf {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {n d M₁ M₂ : ℕ} (hd : d < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) {ε : ℝ} (_hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1)
    (hdec : ∀ (B : ℕ) (_ : 1 ≤ B),
      ∃ dec : Fin B → Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ →
          (Fin (B * n + d) → Y) → Fin M₁ × Fin M₂,
        ∀ blk : Fin B,
          multiBlockInformedAvgError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ blk ≤ ε)
    (S : SubsetId) :
    let p₁ := phaseMarginal hM₁ enc₁
    let p₂ := phaseMarginal hM₂ enc₂
    (1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1 ≤
      ∑ j : Fin n, macF_S W S (p₁ j)
        (p₂ ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩) := by
  have hlog1 : 0 ≤ log2 (M₁ : ℝ) := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₁)) (Real.log_pos (by norm_num)).le
  have hlog2 : 0 ≤ log2 (M₂ : ℝ) := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₂)) (Real.log_pos (by norm_num)).le
  have hB1 : ∃ dec1 : Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → (Fin (n + d) → Y) → Fin M₁ × Fin M₂,
      informedBlockError W hd enc₁ enc₂ dec1 d₁ d₂ hd₁ hd₂ ≤ ε := by
    obtain ⟨dec, hdec_err⟩ := hdec 1 le_rfl
    let eY : (Fin (1 * n + d) → Y) ≃ (Fin (n + d) → Y) :=
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Y)
    let dec1 : Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → (Fin (n + d) → Y) → Fin M₁ × Fin M₂ :=
      fun m₁p m₁n m₂p m₂n y => dec ⟨0, Nat.zero_lt_one⟩ m₁p m₁n m₂p m₂n (eY.symm y)
    refine ⟨dec1, le_trans (le_of_eq ?_) (hdec_err ⟨0, Nat.zero_lt_one⟩)⟩
    unfold informedBlockError multiBlockInformedAvgError
    have hMne : ¬ (M₁ = 0 ∨ M₂ = 0) := by omega
    simp only [hMne, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun m₁p _ => ?_
    let e1 : (Fin 1 → Fin M₁) ≃ Fin M₁ := Equiv.funUnique (Fin 1) (Fin M₁)
    let e2 : (Fin 1 → Fin M₂) ≃ Fin M₂ := Equiv.funUnique (Fin 1) (Fin M₂)
    refine (Fintype.sum_equiv e1.symm _ _ fun m₁c => ?_)
    refine Finset.sum_congr rfl fun m₁n _ => Finset.sum_congr rfl fun m₂p _ => ?_
    refine (Fintype.sum_equiv e2.symm _ _ fun m₂c => ?_)
    refine Finset.sum_congr rfl fun m₂n _ => ?_
    refine Fintype.sum_equiv eY.symm _ _ fun y => ?_
    let eIdx : Fin (1 * n + d) ≃ Fin (n + d) := finCongr (by omega)
    have hsym1 : ∀ t : Fin (1 * n + d),
        multiBlockSym hd enc₁ m₁p (e1.symm m₁c) m₁n d₁ hd₁ t =
          shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ (eIdx t) := fun t => by
      have htv : (eIdx t).val = t.val := rfl
      unfold multiBlockSym shiftedSym; dsimp only [e1]
      split_ifs with h1 h2 h3 h4 h5 <;> try (exfalso; omega)
      · congr 1
      · congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega), htv]
      · congr 1; apply Fin.ext; dsimp only; omega
    have hsym2 : ∀ t : Fin (1 * n + d),
        multiBlockSym hd enc₂ m₂p (e2.symm m₂c) m₂n d₂ hd₂ t =
          shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ (eIdx t) := fun t => by
      have htv : (eIdx t).val = t.val := rfl
      unfold multiBlockSym shiftedSym; dsimp only [e2]
      split_ifs with h1 h2 h3 h4 h5 <;> try (exfalso; omega)
      · congr 1
      · congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega), htv]
      · congr 1; apply Fin.ext; dsimp only; omega
    have hdec_eq : dec1 m₁p m₁n m₂p m₂n y = dec ⟨0, Nat.zero_lt_one⟩ m₁p m₁n m₂p m₂n (eY.symm y) := rfl
    have he1_0 : e1.symm m₁c ⟨0, Nat.zero_lt_one⟩ = m₁c := rfl
    have he2_0 : e2.symm m₂c ⟨0, Nat.zero_lt_one⟩ = m₂c := rfl
    rw [hdec_eq, he1_0, he2_0]
    split_ifs with h
    · unfold DMC.power
      refine Fintype.prod_equiv eIdx.symm _ _ fun t => ?_
      dsimp only
      have ht1 := hsym1 (eIdx.symm t)
      have ht2 := hsym2 (eIdx.symm t)
      rw [Equiv.apply_symm_apply] at ht1 ht2
      have hy : eY.symm y (eIdx.symm t) = y t := by
        dsimp only [eY, eIdx, Equiv.arrowCongr, Equiv.refl]; simp
      rw [ht1, ht2, hy]
    · rfl
  cases S with
  | s1 =>
    obtain ⟨dec1, hdec1⟩ := hB1
    have h := lemma2_phase_converse_s1_informed W hd hM₁ hM₂ enc₁ enc₂ dec1 d₁ d₂ hd₁ hd₂
    dsimp only [rateSum] at h ⊢; nlinarith
  | s2 =>
    obtain ⟨dec1, hdec1⟩ := hB1
    have h := lemma2_phase_converse_s2_informed W hd hM₁ hM₂ enc₁ enc₂ dec1 d₁ d₂ hd₁ hd₂
    dsimp only [rateSum] at h ⊢; nlinarith
  | s12 =>
    have h := lemma2_phase_converse_s12_multi W hd hM₁ hM₂ enc₁ enc₂ d₁ d₂ hd₁ hd₂ ε hdec
    dsimp only [rateSum] at h ⊢; exact h

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
