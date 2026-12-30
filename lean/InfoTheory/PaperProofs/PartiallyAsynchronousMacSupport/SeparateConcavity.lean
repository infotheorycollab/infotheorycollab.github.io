import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.PhaseConverse
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RankOneAndCrossing

/-!
# Separate Concavity, Continuity of `f_S`, Closedness of `C_async`, and `W_K` Mutual Information

Shared analytic infrastructure used by Theorem 2, Theorem 3, and Proposition 1:
1. Convex combination / finite average of `ProbDist` (`avgProbDist`) and concavity of `shannonEntropy`.
2. Separate concavity of `macF_S W S p q` in `p` (for fixed `q`) and in `q` (for fixed `p`),
   including finite-average Jensen inequality.
3. Explicit Audenaert–Zhang continuity modulus for `macF_S W S` via
   `InfoTheory.Bridge.shannonEntropy_continuity_sharp` (already proved in `InfoTheory.Bridge`!).
4. Closedness of `cAsync W` (via sequential compactness of `ProbDist X₁ × ProbDist X₂`).
5. Exact `W_K` mutual information identities (eq. (14)) and `cAsyncRay (collisionMac K) 1 1 = 1 + log2 K / 4`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### Finite-Weight Convex Combinations of `ProbDist` and Concavity of `shannonEntropy` -/

/-- Weighted convex combination `∑ i, w i • P i` of finite distributions. -/
def mixProbDist {ι α : Type*} [Fintype ι] [Fintype α]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1)
    (P : ι → ProbDist α) : ProbDist α where
  pmf := fun a => ∑ i : ι, w i * (P i).pmf a
  nonneg := fun a => Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((P i).nonneg a)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (P _).sum_one, mul_one]
    exact hsum

/-- Uniform average `(1 / n) ∑ j : Fin n, P j` of `n > 0` distributions. -/
noncomputable def avgProbDist {n : ℕ} (hn : 0 < n) {α : Type*} [Fintype α]
    (P : Fin n → ProbDist α) : ProbDist α :=
  mixProbDist (fun _ : Fin n => (1 : ℝ) / (n : ℝ)) (fun _ => by positivity)
    (by simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]) P

/-- Concavity of Shannon entropy for finite convex combinations:
    `∑ i, w i * H(P i) ≤ H(mixProbDist w P)`.
    Proof: `H(X) - H(X | I) = I(I; X) ≥ 0` on the mixture `(I, X)`! -/
theorem shannonEntropy_mix_ge {ι α : Type*} [Fintype ι] [Fintype α]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1)
    (P : ι → ProbDist α) :
    ∑ i : ι, w i * shannonEntropy (P i) ≤ shannonEntropy (mixProbDist w hw hsum P) := by
  let Pw : ProbDist ι := ⟨w, hw, hsum⟩
  let W : DMC ι α :=
    { trans := fun i a => (P i).pmf a
      nonneg := fun i a => (P i).nonneg a
      sum_one := fun i => (P i).sum_one }
  have hmi : 0 ≤ mutualInfo (W.joint Pw) := mutualInfo_nonneg _
  rw [mutualInfo_dmc_joint] at hmi
  have hsnd : (W.joint Pw).snd = mixProbDist w hw hsum P := by
    unfold ProbDist.snd DMC.joint mixProbDist W Pw; rfl
  have hrow : ∀ i, dmcRowDist W i = P i := fun _ => rfl
  rw [hsnd] at hmi
  simp_rw [hrow] at hmi
  linarith

/-- Concavity of `DMC.mutualInfo` in the input distribution `P` (fixed channel `W`):
    `∑ i, w i * I(P_i; W) ≤ I(mixProbDist w P; W)`. -/
theorem dmc_mutualInfo_mix_ge {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (W : DMC α β) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1)
    (P : ι → ProbDist α) :
    ∑ i : ι, w i * mutualInfo (W.joint (P i)) ≤
      mutualInfo (W.joint (mixProbDist w hw hsum P)) := by
  simp_rw [mutualInfo_dmc_joint, mul_sub, Finset.sum_sub_distrib]
  have hout : (W.joint (mixProbDist w hw hsum P)).snd =
      mixProbDist w hw hsum (fun i => (W.joint (P i)).snd) := by
    unfold ProbDist.snd DMC.joint mixProbDist
    congr; funext y; dsimp only
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  have hconc := shannonEntropy_mix_ge w hw hsum (fun i => (W.joint (P i)).snd)
  have hcond : ∑ i : ι, w i * ∑ x : α, (P i).pmf x * shannonEntropy (dmcRowDist W x) =
      ∑ x : α, (mixProbDist w hw hsum P).pmf x * shannonEntropy (dmcRowDist W x) := by
    unfold mixProbDist; dsimp only
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hout, hcond]
  linarith

/-! ### Separate Concavity of `macF_S` in `p` and `q` -/

/-- Separate concavity of `macF_S W S p q` in `p` (for fixed `q`). -/
theorem macF_S_concave_left {ι : Type*} [Fintype ι]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1)
    (p : ι → ProbDist X₁) (q : ProbDist X₂) :
    ∑ i : ι, w i * macF_S W S (p i) q ≤ macF_S W S (mixProbDist w hw hsum p) q := by
  cases S with
  | s1 =>
    simp_rw [macF_S_s1_eq_avg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x₂ _ => ?_
    let V : DMC X₁ Y :=
      { trans := fun x₁ y => W.trans (x₁, x₂) y
        nonneg := fun x₁ y => W.nonneg (x₁, x₂) y
        sum_one := fun x₁ => W.sum_one (x₁, x₂) }
    have hpull : ∑ i : ι, w i * (q.pmf x₂ * mutualInfo (V.joint (p i))) =
        q.pmf x₂ * ∑ i : ι, w i * mutualInfo (V.joint (p i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    change ∑ i : ι, w i * (q.pmf x₂ * mutualInfo (V.joint (p i))) ≤
      q.pmf x₂ * mutualInfo (V.joint (mixProbDist w hw hsum p))
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (dmc_mutualInfo_mix_ge V w hw hsum p) (q.nonneg x₂)
  | s2 =>
    -- `macF_S W .s2 p q` is LINEAR in `p`!
    let Wswap : MACChannel X₂ X₁ Y :=
      { trans := fun x y => W.trans (x.2, x.1) y
        nonneg := fun x y => W.nonneg (x.2, x.1) y
        sum_one := fun x => W.sum_one (x.2, x.1) }
    have hswap : ∀ p' : ProbDist X₁, macF_S W .s2 p' q = macF_S Wswap .s1 q p' := fun p' => by
      dsimp only [macF_S]; congr 1
      classical
      unfold ProbDist.map DMC.joint ProbDist.prod Wswap
      congr; funext ⟨a₂, b, a₁⟩; dsimp only
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single a₂]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a₂]
            · rw [Finset.sum_eq_single a₁]
              · rw [Finset.sum_eq_single b]
                · simp only [↓reduceIte]; ring
                · intro b' _ hb; simp [hb]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro a₁' _ ha; simp [ha]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a₂' _ ha; simp [ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b' _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₂' _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a₁' _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hswap, macF_S_s1_eq_avg]
    apply le_of_eq
    unfold mixProbDist; dsimp only
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun i _ => by ring
  | s12 =>
    -- `(mixProbDist w p).prod q = mixProbDist w (fun i => (p i).prod q)`, then apply `dmc_mutualInfo_mix_ge`!
    dsimp only [macF_S]
    have hprod_mix : (mixProbDist w hw hsum p).prod q = mixProbDist w hw hsum (fun i => (p i).prod q) := by
      unfold ProbDist.prod mixProbDist; congr; funext ⟨x₁, x₂⟩; dsimp only
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hprod_mix]
    exact dmc_mutualInfo_mix_ge W w hw hsum (fun i => (p i).prod q)

/-- Separate concavity of `macF_S W S p q` in `q` (for fixed `p`). -/
theorem macF_S_concave_right {ι : Type*} [Fintype ι]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1)
    (p : ProbDist X₁) (q : ι → ProbDist X₂) :
    ∑ i : ι, w i * macF_S W S p (q i) ≤ macF_S W S p (mixProbDist w hw hsum q) := by
  let Wswap : MACChannel X₂ X₁ Y :=
    { trans := fun x y => W.trans (x.2, x.1) y
      nonneg := fun x y => W.nonneg (x.2, x.1) y
      sum_one := fun x => W.sum_one (x.2, x.1) }
  let Sswap : SubsetId := match S with | .s1 => .s2 | .s2 => .s1 | .s12 => .s12
  have hswap : ∀ q' : ProbDist X₂, macF_S W S p q' = macF_S Wswap Sswap q' p := fun q' => by
    cases S with
    | s1 =>
      dsimp only [macF_S, Sswap]; congr 1
      classical
      unfold ProbDist.map DMC.joint ProbDist.prod Wswap
      congr; funext ⟨a₁, b, a₂⟩; dsimp only
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single a₂]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a₂]
            · rw [Finset.sum_eq_single a₁]
              · rw [Finset.sum_eq_single b]
                · simp only [↓reduceIte]; ring
                · intro b' _ hb; simp [hb]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro a₁' _ ha; simp [ha]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a₂' _ ha; simp [ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b' _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₂' _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a₁' _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    | s2 =>
      dsimp only [macF_S, Sswap]; congr 1
      classical
      unfold ProbDist.map DMC.joint ProbDist.prod Wswap
      congr; funext ⟨a₂, b, a₁⟩; dsimp only
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single a₂]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a₂]
            · rw [Finset.sum_eq_single a₁]
              · rw [Finset.sum_eq_single b]
                · simp only [↓reduceIte]; ring
                · intro b' _ hb; simp [hb]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro a₁' _ ha; simp [ha]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a₂' _ ha; simp [ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b' _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₂' _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a₁' _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    | s12 =>
      dsimp only [macF_S, Sswap]
      let e : ((X₁ × X₂) × Y) ≃ ((X₂ × X₁) × Y) :=
        { toFun := fun t => ((t.1.2, t.1.1), t.2)
          invFun := fun t => ((t.1.2, t.1.1), t.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      have hJ : (W.joint (p.prod q')).map e = Wswap.joint (q'.prod p) := by
        classical
        unfold ProbDist.map DMC.joint ProbDist.prod Wswap
        congr; funext ⟨⟨a₂, a₁⟩, b⟩; dsimp only
        rw [Finset.sum_eq_single ((a₁, a₂), b)]
        · simp [e, mul_comm]
        · intro t _ hne; split_ifs with h
          · exfalso; apply hne; have := congrArg e.symm h; simpa [e] using this
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold mutualInfo
      have hfst : (W.joint (p.prod q')).fst = p.prod q' := dmc_joint_fst _ _
      have hfst' : (Wswap.joint (q'.prod p)).fst = q'.prod p := dmc_joint_fst _ _
      have hsnd : (W.joint (p.prod q')).snd = (Wswap.joint (q'.prod p)).snd := by
        rw [← hJ, ← probDist_map_snd (ProbDist.map e _), map_comp_eq]; exact (probDist_map_snd _).symm
      rw [hfst, hfst', ← hsnd, ← hJ, shannonEntropy_map_equiv e, shannonEntropy_prod, shannonEntropy_prod]
      ring
  simp_rw [hswap]
  exact macF_S_concave_left Wswap Sswap w hw hsum q p

/-- Double-average Jensen inequality for `macF_S`:
    `(1 / n²) ∑ i, ∑ j, f_S(p_i, q_j) ≤ f_S(avg p, avg q)`. -/
theorem macF_S_double_avg_le {n : ℕ} (hn : 0 < n) (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : Fin n → ProbDist X₁) (q : Fin n → ProbDist X₂) :
    ((1 : ℝ) / ((n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n, macF_S W S (p i) (q j) ≤
      macF_S W S (avgProbDist hn p) (avgProbDist hn q) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : ∀ i : Fin n, (1 / (n : ℝ)) * ∑ j : Fin n, macF_S W S (p i) (q j) ≤
      macF_S W S (p i) (avgProbDist hn q) := fun i => by
    rw [Finset.mul_sum]
    exact macF_S_concave_right W S (fun _ => 1 / (n : ℝ)) (fun _ => by positivity)
      (by simp [hn_pos.ne']) (p i) q
  have h2 : (1 / (n : ℝ)) * ∑ i : Fin n, macF_S W S (p i) (avgProbDist hn q) ≤
      macF_S W S (avgProbDist hn p) (avgProbDist hn q) := by
    rw [Finset.mul_sum]
    exact macF_S_concave_left W S (fun _ => 1 / (n : ℝ)) (fun _ => by positivity)
      (by simp [hn_pos.ne']) p (avgProbDist hn q)
  have hrew : ((1 : ℝ) / ((n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n, macF_S W S (p i) (q j) =
      (1 / (n : ℝ)) * ∑ i : Fin n, ((1 / (n : ℝ)) * ∑ j : Fin n, macF_S W S (p i) (q j)) := by
    rw [← Finset.mul_sum]; ring
  rw [hrew]
  exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h1 i) (by positivity)) h2

/-! ### Audenaert–Zhang Continuity Modulus for `macF_S` and Closedness of `cAsync` -/

/-- TV distance of product distributions: `TV(p × q, p' × q') ≤ TV(p, p') + TV(q, q')`. -/
lemma tvDistance_prod_le (p p' : ProbDist X₁) (q q' : ProbDist X₂) :
    tvDistance (p.prod q) (p'.prod q') ≤ tvDistance p p' + tvDistance q q' := by
  unfold tvDistance ProbDist.prod
  rw [Fintype.sum_prod_type]
  have htri : ∀ x₁ x₂, |p.pmf x₁ * q.pmf x₂ - p'.pmf x₁ * q'.pmf x₂| ≤
      |p.pmf x₁ - p'.pmf x₁| * q.pmf x₂ + p'.pmf x₁ * |q.pmf x₂ - q'.pmf x₂| := fun x₁ x₂ => by
    have h1 : p.pmf x₁ * q.pmf x₂ - p'.pmf x₁ * q'.pmf x₂ =
        (p.pmf x₁ - p'.pmf x₁) * q.pmf x₂ + p'.pmf x₁ * (q.pmf x₂ - q'.pmf x₂) := by ring
    rw [h1]
    calc |(p.pmf x₁ - p'.pmf x₁) * q.pmf x₂ + p'.pmf x₁ * (q.pmf x₂ - q'.pmf x₂)|
        ≤ |(p.pmf x₁ - p'.pmf x₁) * q.pmf x₂| + |p'.pmf x₁ * (q.pmf x₂ - q'.pmf x₂)| := abs_add_le _ _
      _ = |p.pmf x₁ - p'.pmf x₁| * q.pmf x₂ + p'.pmf x₁ * |q.pmf x₂ - q'.pmf x₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (q.nonneg x₂), abs_of_nonneg (p'.nonneg x₁)]
  have hsum : ∑ x₁ : X₁, ∑ x₂ : X₂, |p.pmf x₁ * q.pmf x₂ - p'.pmf x₁ * q'.pmf x₂| ≤
      (∑ x₁ : X₁, |p.pmf x₁ - p'.pmf x₁|) + (∑ x₂ : X₂, |q.pmf x₂ - q'.pmf x₂|) := by
    calc ∑ x₁ : X₁, ∑ x₂ : X₂, |p.pmf x₁ * q.pmf x₂ - p'.pmf x₁ * q'.pmf x₂|
        ≤ ∑ x₁ : X₁, ∑ x₂ : X₂, (|p.pmf x₁ - p'.pmf x₁| * q.pmf x₂ + p'.pmf x₁ * |q.pmf x₂ - q'.pmf x₂|) :=
          Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => htri x₁ x₂
      _ = (∑ x₁ : X₁, |p.pmf x₁ - p'.pmf x₁|) + (∑ x₂ : X₂, |q.pmf x₂ - q'.pmf x₂|) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, q.sum_one, mul_one, ← Finset.sum_mul, p'.sum_one, one_mul]
  linarith

/-- TV data processing through a DMC `W`: `TV(W.joint P, W.joint Q) = TV(P, Q)`. -/
lemma tvDistance_dmc_joint {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (P Q : ProbDist α) :
    tvDistance (W.joint P) (W.joint Q) = tvDistance P Q := by
  unfold tvDistance DMC.joint
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hterm : ∀ y : β, |P.pmf x * W.trans x y - Q.pmf x * W.trans x y| =
      |P.pmf x - Q.pmf x| * W.trans x y := fun y => by
    rw [← sub_mul, abs_mul, abs_of_nonneg (W.nonneg x y)]
  simp_rw [hterm, ← Finset.mul_sum, W.sum_one, mul_one]

/-- TV data processing along a deterministic map: `TV(P.map f, Q.map f) ≤ TV(P, Q)`. -/
lemma tvDistance_map_le {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (P Q : ProbDist α) :
    tvDistance (P.map f) (Q.map f) ≤ tvDistance P Q := by
  classical
  unfold tvDistance ProbDist.map
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ b : β, |(∑ a : α, if f a = b then P.pmf a else 0) - (∑ a : α, if f a = b then Q.pmf a else 0)|
      = ∑ b : β, |∑ a : α, if f a = b then P.pmf a - Q.pmf a else 0| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    _ ≤ ∑ b : β, ∑ a : α, |if f a = b then P.pmf a - Q.pmf a else 0| :=
        Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, |P.pmf a - Q.pmf a| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (f a)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Continuity of `binaryEntropy` on `ℝ` (via `Real.continuous_mul_log`). -/
lemma continuous_binaryEntropy : Continuous binaryEntropy := by
  have hneg : ∀ x : ℝ, negPLogP x = -(max 0 x * Real.log (max 0 x)) / Real.log 2 := fun x => by
    unfold negPLogP log2
    by_cases hx : x ≤ 0
    · rw [if_pos hx, max_eq_left hx]; simp
    · rw [if_neg hx, max_eq_right (le_of_not_ge hx)]; ring
  have h1 : ∀ p : ℝ, binaryEntropy p =
      -(max 0 p * Real.log (max 0 p)) / Real.log 2 +
      -(max 0 (1 - p) * Real.log (max 0 (1 - p))) / Real.log 2 := fun p => by
    unfold binaryEntropy; rw [hneg, hneg]
  rw [funext h1]
  have hc1 : Continuous (fun p : ℝ => -(max 0 p * Real.log (max 0 p)) / Real.log 2) :=
    ((Real.continuous_mul_log.comp (continuous_const.max continuous_id)).neg).div_const _
  have hc2 : Continuous (fun p : ℝ => -(max 0 (1 - p) * Real.log (max 0 (1 - p))) / Real.log 2) :=
    ((Real.continuous_mul_log.comp (continuous_const.max (continuous_const.sub continuous_id))).neg).div_const _
  exact hc1.add hc2

/-- Monotonicity of `binaryEntropy` on `[0, 1/2]`, proved via concavity of `shannonEntropy`. -/
lemma binaryEntropy_mono_Icc {t s : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1 / 2) :
    binaryEntropy t ≤ binaryEntropy s := by
  by_cases hts_eq : t = s
  · rw [hts_eq]
  have ht_lt : t < 1 / 2 := lt_of_lt_of_le (lt_of_le_of_ne hts hts_eq) hs
  have hden : 0 < 1 - 2 * t := by linarith
  let lam : ℝ := (1 - t - s) / (1 - 2 * t)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one hden]; linarith
  let w : Bool → ℝ := fun b => if b then lam else 1 - lam
  have hw : ∀ b, 0 ≤ w b := fun b => by cases b <;> dsimp [w] <;> linarith
  have hsum : ∑ b : Bool, w b = 1 := by simp [w]
  let P : Bool → ProbDist Bool := fun b =>
    if b then ProbDist.bernoulli t ht0 (by linarith)
    else ProbDist.bernoulli (1 - t) (by linarith) (by linarith)
  have hmix : mixProbDist w hw hsum P = ProbDist.bernoulli s (by linarith) (by linarith) := by
    have hlam_eq : lam * (1 - 2 * t) = 1 - t - s := div_mul_cancel₀ _ hden.ne'
    unfold mixProbDist; congr; funext b
    rw [Fintype.sum_bool]
    cases b
    · dsimp [w, P, ProbDist.bernoulli]
      calc lam * (1 - t) + (1 - lam) * (1 - (1 - t)) = t + lam * (1 - 2 * t) := by ring
        _ = 1 - s := by rw [hlam_eq]; ring
    · dsimp [w, P, ProbDist.bernoulli]
      calc lam * t + (1 - lam) * (1 - t) = (1 - t) - lam * (1 - 2 * t) := by ring
        _ = s := by rw [hlam_eq]; ring
  have hsh_t : shannonEntropy (ProbDist.bernoulli t ht0 (by linarith)) = binaryEntropy t := by
    unfold shannonEntropy binaryEntropy ProbDist.bernoulli; simp
  have hsh_1t : shannonEntropy (ProbDist.bernoulli (1 - t) (by linarith) (by linarith)) = binaryEntropy t := by
    unfold shannonEntropy binaryEntropy ProbDist.bernoulli; simp [add_comm]
  have hsh_s : shannonEntropy (ProbDist.bernoulli s (by linarith) (by linarith)) = binaryEntropy s := by
    unfold shannonEntropy binaryEntropy ProbDist.bernoulli; simp
  have hconc := shannonEntropy_mix_ge w hw hsum P
  rw [hmix, hsh_s] at hconc
  simp only [Fintype.sum_bool, w, P, ↓reduceIte, Bool.false_eq_true, hsh_t, hsh_1t] at hconc
  linarith

private lemma ent_continuity_of_card_le {α : Type*} [Fintype α] (N : ℕ) (hN : 1 ≤ N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 2 * δ ≤ 1 / 2)
    (A B : ProbDist α) (htv : tvDistance A B ≤ 2 * δ) (hcard : Fintype.card α ≤ N) :
    |shannonEntropy A - shannonEntropy B| ≤
      binaryEntropy (2 * δ) + 2 * δ * log2 (N : ℝ) := by
  have hsharp := shannonEntropy_continuity_sharp A B
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_nn : 0 ≤ log2 (N : ℝ) := by
    unfold log2; exact div_nonneg (Real.log_nonneg hN_ge1) (Real.log_pos (by norm_num)).le
  by_cases hc : Fintype.card α ≤ 1
  · rw [shannonEntropy_eq_zero_of_card_le_one A hc, shannonEntropy_eq_zero_of_card_le_one B hc,
      sub_self, abs_zero]
    have hh2_nn : 0 ≤ binaryEntropy (2 * δ) :=
      InfoTheory.Known.binaryEntropy_nonneg (by linarith) (by linarith)
    nlinarith
  · push_neg at hc
    have htv0 : 0 ≤ tvDistance A B := tvDistance_nonneg A B
    have h1 : binaryEntropy (tvDistance A B) ≤ binaryEntropy (2 * δ) :=
      binaryEntropy_mono_Icc htv0 htv hδ
    have hmax : max (1 : ℝ) ((Fintype.card α - 1 : ℕ) : ℝ) = ((Fintype.card α - 1 : ℕ) : ℝ) :=
      max_eq_right (by exact_mod_cast (by omega : 1 ≤ Fintype.card α - 1))
    have hlogb_eq : Real.logb 2 (max (1 : ℝ) ((Fintype.card α - 1 : ℕ) : ℝ)) =
        log2 ((Fintype.card α - 1 : ℕ) : ℝ) := by
      rw [hmax]; rfl
    have hlog_le : log2 ((Fintype.card α - 1 : ℕ) : ℝ) ≤ log2 (N : ℝ) := by
      unfold log2
      refine div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < Fintype.card α - 1)) ?_)
        (Real.log_pos (by norm_num)).le
      exact_mod_cast (by omega : Fintype.card α - 1 ≤ N)
    have h2 : tvDistance A B * log2 ((Fintype.card α - 1 : ℕ) : ℝ) ≤ 2 * δ * log2 (N : ℝ) :=
      mul_le_mul htv hlog_le (by
        unfold log2; exact div_nonneg
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card α - 1)))
          (Real.log_pos (by norm_num)).le) (by linarith)
    have hsub : (Fintype.card α : ℝ) - 1 = ((Fintype.card α - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub, hlogb_eq] at hsharp
    linarith

private lemma condMutualInfo_continuity_of_card_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (N : ℕ) (hN : 1 ≤ N) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 2 * δ ≤ 1 / 2)
    (Q Q' : ProbDist (A × B × C)) (hTV : tvDistance Q Q' ≤ 2 * δ)
    (hcAC : Fintype.card (A × C) ≤ N) (hcBC : Fintype.card (B × C) ≤ N)
    (hcABC : Fintype.card (A × B × C) ≤ N) (hcC : Fintype.card C ≤ N) :
    |condMutualInfo Q - condMutualInfo Q'| ≤
      4 * (binaryEntropy (2 * δ) + 2 * δ * log2 (N : ℝ)) := by
  unfold condMutualInfo
  let fAC : A × B × C → A × C := fun t => (t.1, t.2.2)
  let fBC : A × B × C → B × C := fun t => (t.2.1, t.2.2)
  let fC : A × B × C → C := fun t => t.2.2
  have h1 := ent_continuity_of_card_le N hN hδ0 hδ (Q.map fAC) (Q'.map fAC)
    (le_trans (tvDistance_map_le fAC Q Q') hTV) hcAC
  have h2 := ent_continuity_of_card_le N hN hδ0 hδ (Q.map fBC) (Q'.map fBC)
    (le_trans (tvDistance_map_le fBC Q Q') hTV) hcBC
  have h3 := ent_continuity_of_card_le N hN hδ0 hδ Q Q' hTV hcABC
  have h4 := ent_continuity_of_card_le N hN hδ0 hδ (Q.map fC) (Q'.map fC)
    (le_trans (tvDistance_map_le fC Q Q') hTV) hcC
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith

/-- Explicit Audenaert–Zhang continuity modulus for `macF_S W S` (used in Theorem 2(2)):
    if `TV(p, p') ≤ δ` and `TV(q, q') ≤ δ` with `2 * δ ≤ 1 / 2`, then
    `|f_S(p, q) - f_S(p', q')| ≤ 4 * (h_2(2δ) + 2δ * log2(|X₁| * |X₂| * |Y|))`. -/
theorem macF_S_continuity_audenaert [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p p' : ProbDist X₁) (q q' : ProbDist X₂) {δ : ℝ}
    (hp : tvDistance p p' ≤ δ) (hq : tvDistance q q' ≤ δ) (hδ : 2 * δ ≤ 1 / 2) :
    let N : ℝ := (Fintype.card X₁ * Fintype.card X₂ * Fintype.card Y : ℕ)
    |macF_S W S p q - macF_S W S p' q'| ≤ 4 * (binaryEntropy (2 * δ) + 2 * δ * log2 N) := by
  dsimp only
  let Nnat : ℕ := Fintype.card X₁ * Fintype.card X₂ * Fintype.card Y
  have hN1 : 1 ≤ Nnat := Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) Fintype.card_pos
  have hTV_J : tvDistance (W.joint (p.prod q)) (W.joint (p'.prod q')) ≤ 2 * δ := by
    rw [tvDistance_dmc_joint]
    linarith [tvDistance_prod_le p p' q q']
  have hδ0 : 0 ≤ δ := le_trans (tvDistance_nonneg p p') hp
  have hlogN_nn : 0 ≤ log2 (Nnat : ℝ) := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) (Real.log_pos (by norm_num)).le
  have hcard1 : Fintype.card X₁ ≤ Nnat :=
    le_trans (Nat.le_mul_of_pos_right _ Fintype.card_pos) (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have hcard2 : Fintype.card X₂ ≤ Nnat :=
    le_trans (Nat.le_mul_of_pos_left _ Fintype.card_pos) (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have hcardY : Fintype.card Y ≤ Nnat :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have hcard12 : Fintype.card (X₁ × X₂) ≤ Nnat := by
    rw [Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hcard21 : Fintype.card (X₂ × X₁) ≤ Nnat := by
    rw [Fintype.card_prod, mul_comm]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hcard1Y : Fintype.card (Y × X₂) ≤ Nnat := by
    rw [Fintype.card_prod, mul_comm]
    dsimp [Nnat]; rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hcard2Y : Fintype.card (Y × X₁) ≤ Nnat := by
    rw [Fintype.card_prod]
    have : Fintype.card Y * Fintype.card X₁ ≤ Fintype.card X₂ * (Fintype.card Y * Fintype.card X₁) :=
      Nat.le_mul_of_pos_left _ Fintype.card_pos
    have heq : Fintype.card X₂ * (Fintype.card Y * Fintype.card X₁) = Nnat := by dsimp [Nnat]; ring
    omega
  have hcardAll1 : Fintype.card (X₁ × Y × X₂) ≤ Nnat := by
    simp only [Fintype.card_prod, Nnat]; exact le_of_eq (by ring)
  have hcardAll2 : Fintype.card (X₂ × Y × X₁) ≤ Nnat := by
    simp only [Fintype.card_prod, Nnat]; exact le_of_eq (by ring)
  have hcardAll12 : Fintype.card ((X₁ × X₂) × Y) ≤ Nnat := by
    simp only [Fintype.card_prod, Nnat]; exact le_rfl
  cases S with
  | s1 =>
    exact condMutualInfo_continuity_of_card_le Nnat hN1 hδ0 hδ _ _
      (le_trans (tvDistance_map_le (fun t : (X₁ × X₂) × Y => (t.1.1, t.2, t.1.2)) _ _) hTV_J)
      hcard12 hcard1Y hcardAll1 hcard2
  | s2 =>
    exact condMutualInfo_continuity_of_card_le Nnat hN1 hδ0 hδ _ _
      (le_trans (tvDistance_map_le (fun t : (X₁ × X₂) × Y => (t.1.2, t.2, t.1.1)) _ _) hTV_J)
      hcard21 hcard2Y hcardAll2 hcard1
  | s12 =>
    dsimp only [macF_S, mutualInfo]
    have h1 := ent_continuity_of_card_le Nnat hN1 hδ0 hδ (W.joint (p.prod q)).fst (W.joint (p'.prod q')).fst
      (by rw [← probDist_map_fst, ← probDist_map_fst]; exact le_trans (tvDistance_map_le Prod.fst _ _) hTV_J) hcard12
    have h2 := ent_continuity_of_card_le Nnat hN1 hδ0 hδ (W.joint (p.prod q)).snd (W.joint (p'.prod q')).snd
      (by rw [← probDist_map_snd, ← probDist_map_snd]; exact le_trans (tvDistance_map_le Prod.snd _ _) hTV_J) hcardY
    have h3 := ent_continuity_of_card_le Nnat hN1 hδ0 hδ (W.joint (p.prod q)) (W.joint (p'.prod q')) hTV_J hcardAll12
    have hh2_nn : 0 ≤ binaryEntropy (2 * δ) := InfoTheory.Known.binaryEntropy_nonneg (by linarith) (by linarith)
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> nlinarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
