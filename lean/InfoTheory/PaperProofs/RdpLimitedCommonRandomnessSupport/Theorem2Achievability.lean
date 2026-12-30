import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Lemma4AndSimplex

/-!
# Theorem 2 Achievability, Full Theorem 2, Proposition 1(b) KL, and Proposition 2(b)

This module completes the finite-alphabet DMS reverse-KL theory:
1. **`etaMix`**: `η`-mixing perturbation on `Option U` preserving `P_X`, `P_Y`, `IsMarkovChain`,
   scaling `I(X; U') = (1 - η) I(X; U)` and `I(Y; U') = (1 - η) I(Y; U)`.
2. **Likelihood encoder & random-codebook analysis**:
   - Deterministic `DmsCode` constructed from any codebook `c : Fin (M * K) → (Fin m → U')`.
   - Shared-channel TV transfer (`tvDistance_shared_channel`), distortion transfer, and
     entropy + cross-entropy KL transfer (`abs_shannonEntropy_sub_le_tv`).
   - Markov selection yielding a deterministic codebook sequence.
3. **Theorem 2 (`thm:dms-rkl`) full operational coding theorem** (`thm_dms_rkl_full`).
4. **Proposition 1(b) (`prop:bss`, KL part)** (`prop_bss_rkl_full`).
5. **Proposition 2(b) (`prop:collapse`, unnormalized reverse KL collapse)** (`prop_collapse_b_full`).
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

private lemma probDist_ext_t2 {β : Type*} [Fintype β] {P Q : ProbDist β}
    (h : ∀ b, P.pmf b = Q.pmf b) : P = Q := by
  cases P; cases Q; congr; funext b; exact h b

private lemma probDist_map_pmf_t2 {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) (b : β) :
    (P.map f).pmf b = ∑ a : α, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map; dsimp only
  try exact Finset.sum_congr rfl fun a _ => by by_cases h : f a = b <;> simp [h]

private lemma probDist_fst_eq_map_t2 {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) : P.fst = P.map Prod.fst := by
  apply probDist_ext_t2; intro a
  change ∑ b : β, P.pmf (a, b) = ∑ p : α × β, if p.1 = a then P.pmf p else 0
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_snd_eq_map_t2 {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) : P.snd = P.map Prod.snd := by
  apply probDist_ext_t2; intro b
  change ∑ a : α, P.pmf (a, b) = ∑ p : α × β, if p.2 = b then P.pmf p else 0
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma expectDist_map_t2 {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) (g : β → ℝ) :
    expectDist (P.map f) g = expectDist P (g ∘ f) := by
  unfold expectDist ProbDist.map; dsimp only [Function.comp_apply]
  calc ∑ b : β, (∑ a : α, if f a = b then P.pmf a else 0) * g b
      = ∑ b : β, ∑ a : α, (if f a = b then P.pmf a * g b else 0) :=
        Finset.sum_congr rfl fun b _ => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    _ = ∑ a : α, ∑ b : β, (if f a = b then P.pmf a * g b else 0) := Finset.sum_comm
    _ = ∑ a : α, P.pmf a * g (f a) := Finset.sum_congr rfl fun a _ => by
        rw [Finset.sum_eq_single (f a)]
        · simp
        · intro b _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h

private lemma iidDist_map_coord_t2 {α : Type*} [Fintype α]
    (P : ProbDist α) (n : ℕ) (i : Fin n) :
    (iidDist P n).map (fun x => x i) = P := by
  apply probDist_ext_t2; intro a
  unfold ProbDist.map; dsimp only
  have hprod : ∑ x : Fin n → α, (if x i = a then ∏ j : Fin n, P.pmf (x j) else 0) =
      ∏ j : Fin n, ∑ b : α, (if j = i then (if b = a then P.pmf b else 0) else P.pmf b) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x i = a
    · rw [ite_eq_left hx]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [hx]
      · simp [hji]
    · rw [ite_eq_right hx]
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx])
  have h1 : (∑ x : Fin n → α, if x i = a then (iidDist P n).pmf x else 0) =
      ∑ x : Fin n → α, if x i = a then ∏ j : Fin n, P.pmf (x j) else 0 :=
    Finset.sum_congr rfl fun x _ => by by_cases h : x i = a <;> simp [h, iidDist]
  rw [h1, hprod, Finset.prod_eq_single i]
  · simp
  · intro j _ hne; simp [hne, P.sum_one]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma log2_one_t2 : log2 1 = 0 := by simp [log2]

private lemma log2_mul_t2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log2 (a * b) = log2 a + log2 b := by
  unfold log2; rw [Real.log_mul ha hb, add_div]

private lemma log2_div_t2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log2 (a / b) = log2 a - log2 b := by
  unfold log2; rw [Real.log_div ha hb, sub_div]

private lemma klDivergence_iidDist_t2 {α : Type*} [Fintype α]
    (PY P : ProbDist α) (n : ℕ) (hac : AbsCont PY P) :
    klDivergence (iidDist PY n) (iidDist P n) = (n : ℝ) * klDivergence PY P := by
  unfold klDivergence
  have hterm : ∀ y : Fin n → α,
      (if (iidDist PY n).pmf y ≤ 0 then 0 else
        (iidDist PY n).pmf y * log2 ((iidDist PY n).pmf y / (iidDist P n).pmf y)) =
      ∑ i : Fin n, (iidDist PY n).pmf y *
        (if PY.pmf (y i) ≤ 0 then 0 else log2 (PY.pmf (y i) / P.pmf (y i))) := by
    intro y
    by_cases hy : (iidDist PY n).pmf y ≤ 0
    · have hy0 : (iidDist PY n).pmf y = 0 := le_antisymm hy ((iidDist PY n).nonneg y)
      rw [ite_eq_left hy, hy0]
      symm; exact Finset.sum_eq_zero fun _ _ => zero_mul _
    · rw [ite_eq_right hy]
      have hy_ne : (iidDist PY n).pmf y ≠ 0 := (lt_of_not_ge hy).ne'
      have hy_i : ∀ i : Fin n, ¬ PY.pmf (y i) ≤ 0 := fun i hle =>
        hy_ne (Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hle (PY.nonneg _)))
      have hy_ine : ∀ i : Fin n, PY.pmf (y i) ≠ 0 := fun i => (lt_of_not_ge (hy_i i)).ne'
      have hp_i : ∀ i : Fin n, P.pmf (y i) ≠ 0 := fun i h0 =>
        hy_ine i (hac (y i) h0)
      have hdiv : (iidDist PY n).pmf y / (iidDist P n).pmf y =
          ∏ i : Fin n, (PY.pmf (y i) / P.pmf (y i)) := by
        change (∏ i : Fin n, PY.pmf (y i)) / (∏ i : Fin n, P.pmf (y i)) = _
        rw [Finset.prod_div_distrib]
      rw [hdiv, ← Finset.mul_sum]
      congr 1
      have hlog_prod : log2 (∏ i : Fin n, (PY.pmf (y i) / P.pmf (y i))) =
          ∑ i : Fin n, log2 (PY.pmf (y i) / P.pmf (y i)) := by
        unfold log2; rw [Real.log_prod fun i _ => div_ne_zero (hy_ine i) (hp_i i), Finset.sum_div]
      rw [hlog_prod]
      exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_right (hy_i i)]
  refine (Finset.sum_congr rfl fun y _ => hterm y).trans ?_
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      ∑ y : Fin n → α, (iidDist PY n).pmf y *
        (if PY.pmf (y i) ≤ 0 then 0 else log2 (PY.pmf (y i) / P.pmf (y i))) =
      ∑ a : α, if PY.pmf a ≤ 0 then 0 else PY.pmf a * log2 (PY.pmf a / P.pmf a) := by
    intro i
    have hm := expectDist_map_t2 (iidDist PY n) (fun y => y i)
      (fun a => if PY.pmf a ≤ 0 then 0 else log2 (PY.pmf a / P.pmf a))
    rw [iidDist_map_coord_t2] at hm
    change expectDist (iidDist PY n)
      ((fun a => if PY.pmf a ≤ 0 then 0 else log2 (PY.pmf a / P.pmf a)) ∘ fun y => y i) = _
    rw [← hm]; unfold expectDist
    exact Finset.sum_congr rfl fun a _ => by
      by_cases ha : PY.pmf a ≤ 0
      · simp [ha, le_antisymm ha (PY.nonneg a)]
      · simp [ha]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 1. Channel Extraction and `η`-Mixing Perturbation on `Option U` -/

/-- Extract conditional channel `P_{X|U}` from a joint distribution `J` on `α × U × α`,
falling back to `J_X` on zero-probability atoms of `U`. -/
noncomputable def condChannelX {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) : Channel U α :=
  let PU := J.map (fun t => t.2.1)
  let PX := J.map (fun t => t.1)
  let PXU := J.map (fun t => (t.1, t.2.1))
  fun u =>
    if hu : PU.pmf u = 0 then PX
    else
      { pmf := fun x => PXU.pmf (x, u) / PU.pmf u
        nonneg := fun x => div_nonneg (PXU.nonneg (x, u)) (PU.nonneg u)
        sum_one := by
          rw [← Finset.sum_div]
          have hsum : ∑ x : α, PXU.pmf (x, u) = PU.pmf u := by
            have h1 : PXU.snd = PU := by
              rw [probDist_snd_eq_map_t2]; unfold PXU PU; rw [map_comp_eq]; rfl
            exact congrArg (fun d => d.pmf u) h1
          rw [hsum, div_self hu] }

/-- Extract conditional channel `P_{Y|U}` from a joint distribution `J` on `α × U × α`,
falling back to `J_Y` on zero-probability atoms of `U`. -/
noncomputable def condChannelY {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) : Channel U α :=
  let PU := J.map (fun t => t.2.1)
  let PY := J.map (fun t => t.2.2)
  let PYU := J.map (fun t => (t.2.2, t.2.1))
  fun u =>
    if hu : PU.pmf u = 0 then PY
    else
      { pmf := fun y => PYU.pmf (y, u) / PU.pmf u
        nonneg := fun y => div_nonneg (PYU.nonneg (y, u)) (PU.nonneg u)
        sum_one := by
          rw [← Finset.sum_div]
          have hsum : ∑ y : α, PYU.pmf (y, u) = PU.pmf u := by
            have h1 : PYU.snd = PU := by
              rw [probDist_snd_eq_map_t2]; unfold PYU PU; rw [map_comp_eq]; rfl
            exact congrArg (fun d => d.pmf u) h1
          rw [hsum, div_self hu] }

lemma jointOfChannel_condChannelX {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) :
    jointOfChannel (J.map (fun t => t.2.1)) (condChannelX J) =
      J.map (fun t => (t.2.1, t.1)) := by
  apply probDist_ext_t2; rintro ⟨u, x⟩
  change (J.map (fun t => t.2.1)).pmf u * (condChannelX J u).pmf x =
    (J.map (fun t => (t.2.1, t.1))).pmf (u, x)
  have hswap : (J.map (fun t => (t.1, t.2.1))).pmf (x, u) =
      (J.map (fun t => (t.2.1, t.1))).pmf (u, x) := by
    unfold ProbDist.map; dsimp only
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : t.1 = x <;> by_cases h2 : t.2.1 = u <;> simp [h1, h2]
  unfold condChannelX
  split_ifs with hu
  · rw [hu, zero_mul]
    have hle : (J.map (fun t => (t.2.1, t.1))).pmf (u, x) ≤ (J.map (fun t => t.2.1)).pmf u := by
      have hfst : (J.map (fun t => (t.2.1, t.1))).fst = J.map (fun t => t.2.1) := by
        rw [probDist_fst_eq_map_t2, map_comp_eq]; rfl
      rw [← hfst]
      exact Finset.single_le_sum (fun b _ => (J.map (fun t => (t.2.1, t.1))).nonneg (u, b))
        (Finset.mem_univ x)
    exact (le_antisymm (hle.trans hu.le) ((J.map (fun t => (t.2.1, t.1))).nonneg (u, x))).symm
  · rw [mul_div_cancel₀ _ hu, hswap]

lemma jointOfChannel_condChannelY {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) :
    jointOfChannel (J.map (fun t => t.2.1)) (condChannelY J) =
      J.map (fun t => (t.2.1, t.2.2)) := by
  apply probDist_ext_t2; rintro ⟨u, y⟩
  change (J.map (fun t => t.2.1)).pmf u * (condChannelY J u).pmf y =
    (J.map (fun t => (t.2.1, t.2.2))).pmf (u, y)
  have hswap : (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u) =
      (J.map (fun t => (t.2.1, t.2.2))).pmf (u, y) := by
    rw [probDist_map_pmf_t2, probDist_map_pmf_t2]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases t with ⟨a, u', y'⟩
    by_cases h1 : y' = y <;> by_cases h2 : u' = u <;> simp [h1, h2]
  unfold condChannelY
  split_ifs with hu
  · rw [hu, zero_mul]
    have hle : (J.map (fun t => (t.2.1, t.2.2))).pmf (u, y) ≤ (J.map (fun t => t.2.1)).pmf u := by
      have hfst : (J.map (fun t => (t.2.1, t.2.2))).fst = J.map (fun t => t.2.1) := by
        rw [probDist_fst_eq_map_t2, map_comp_eq]; rfl
      rw [← hfst]
      exact Finset.single_le_sum (fun b _ => (J.map (fun t => (t.2.1, t.2.2))).nonneg (u, b))
        (Finset.mem_univ y)
    exact (le_antisymm (hle.trans hu.le) ((J.map (fun t => (t.2.1, t.2.2))).nonneg (u, y))).symm
  · change (J.map (fun t => t.2.1)).pmf u * ((J.map (fun t => (t.2.2, t.2.1))).pmf (y, u) /
      (J.map (fun t => t.2.1)).pmf u) = _
    have hu' : (J.map (fun t => t.2.1)).pmf u ≠ 0 := hu
    rw [mul_div_cancel₀ _ hu', hswap]

lemma outputMarginal_condChannelX {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) :
    outputMarginal (J.map (fun t => t.2.1)) (condChannelX J) = J.map (fun t => t.1) := by
  have h := congrArg ProbDist.snd (jointOfChannel_condChannelX J)
  have h1 : (jointOfChannel (J.map (fun t => t.2.1)) (condChannelX J)).snd =
      outputMarginal (J.map (fun t => t.2.1)) (condChannelX J) := by
    apply probDist_ext_t2; intro x; rfl
  rw [h1] at h; rw [h, probDist_snd_eq_map_t2, map_comp_eq]; rfl

lemma outputMarginal_condChannelY {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) :
    outputMarginal (J.map (fun t => t.2.1)) (condChannelY J) = J.map (fun t => t.2.2) := by
  have h := congrArg ProbDist.snd (jointOfChannel_condChannelY J)
  have h1 : (jointOfChannel (J.map (fun t => t.2.1)) (condChannelY J)).snd =
      outputMarginal (J.map (fun t => t.2.1)) (condChannelY J) := by
    apply probDist_ext_t2; intro y; rfl
  rw [h1] at h; rw [h, probDist_snd_eq_map_t2, map_comp_eq]; rfl

lemma absCont_condChannelY {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) (u : U) :
    AbsCont (condChannelY J u) (J.map (fun t => t.2.2)) := by
  intro y hPY
  unfold condChannelY
  split_ifs with hu
  · exact hPY
  · have hle : (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u) ≤ (J.map (fun t => t.2.2)).pmf y := by
      have hfst : (J.map (fun t => (t.2.2, t.2.1))).fst = J.map (fun t => t.2.2) := by
        rw [probDist_fst_eq_map_t2, map_comp_eq]; rfl
      rw [← hfst]
      exact Finset.single_le_sum (fun b _ => (J.map (fun t => (t.2.2, t.2.1))).nonneg (y, b))
        (Finset.mem_univ u)
    have h0 : (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u) = 0 :=
      le_antisymm (hle.trans hPY.le) ((J.map (fun t => (t.2.2, t.2.1))).nonneg (y, u))
    simp [h0]

/-- `η`-mixing perturbation on `Option U`: with probability `1 - η` draw from `J` (setting
`U' = some u`), and with probability `η` draw `(X, Y) ~ P_X × P_Y` independently (`U' = none`). -/
noncomputable def etaMixDist {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ProbDist (α × Option U × α) where
  pmf t := match t.2.1 with
    | some u => (1 - η) * J.pmf (t.1, u, t.2.2)
    | none => η * (J.map (fun s => s.1)).pmf t.1 * (J.map (fun s => s.2.2)).pmf t.2.2
  nonneg t := by
    cases hu : t.2.1 with
    | some u => exact mul_nonneg (by linarith) (J.nonneg _)
    | none => exact mul_nonneg (mul_nonneg hη0 ((J.map _).nonneg _)) ((J.map _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_option]
    have h1 : ∑ x : α, (∑ y : α, η * (J.map (fun s => s.1)).pmf x * (J.map (fun s => s.2.2)).pmf y +
        ∑ u : U, ∑ y : α, (1 - η) * J.pmf (x, u, y)) =
        η * (∑ x : α, (J.map (fun s => s.1)).pmf x) * (∑ y : α, (J.map (fun s => s.2.2)).pmf y) +
        (1 - η) * (∑ t : α × U × α, J.pmf t) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · calc ∑ x : α, ∑ y : α, η * (J.map (fun s => s.1)).pmf x * (J.map (fun s => s.2.2)).pmf y
            = ∑ x : α, (η * (J.map (fun s => s.1)).pmf x) * ∑ y : α, (J.map (fun s => s.2.2)).pmf y :=
              Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ x : α, η * (J.map (fun s => s.1)).pmf x) * ∑ y : α, (J.map (fun s => s.2.2)).pmf y :=
              (Finset.sum_mul _ _ _).symm
          _ = η * (∑ x : α, (J.map (fun s => s.1)).pmf x) * ∑ y : α, (J.map (fun s => s.2.2)).pmf y := by
              rw [← Finset.mul_sum]
      · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
    rw [h1, (J.map _).sum_one, (J.map _).sum_one, J.sum_one]; ring

lemma etaMixDist_map_X {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (etaMixDist J hη0 hη1).map (fun t => t.1) = J.map (fun t => t.1) := by
  apply probDist_ext_t2; intro x
  rw [probDist_map_pmf_t2]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp_rw [ite_true]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_option]
    have hnone : ∑ y : α, (etaMixDist J hη0 hη1).pmf (x, none, y) =
        η * (J.map (fun s => s.1)).pmf x := by
      change ∑ y : α, η * (J.map (fun s => s.1)).pmf x * (J.map (fun s => s.2.2)).pmf y = _
      rw [← Finset.mul_sum, (J.map _).sum_one, mul_one]
    have hsome : ∑ u : U, ∑ y : α, (etaMixDist J hη0 hη1).pmf (x, some u, y) =
        (1 - η) * (J.map (fun s => s.1)).pmf x := by
      change ∑ u : U, ∑ y : α, (1 - η) * J.pmf (x, u, y) = _
      simp_rw [← Finset.mul_sum]
      congr 1; symm
      rw [probDist_map_pmf_t2, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp_rw [ite_true, Fintype.sum_prod_type]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hnone, hsome]; ring
  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma etaMixDist_map_Y {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (etaMixDist J hη0 hη1).map (fun t => t.2.2) = J.map (fun t => t.2.2) := by
  apply probDist_ext_t2; intro y
  rw [probDist_map_pmf_t2, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_option]
  have hsum : ∑ x : α, (∑ y' : α, (if y' = y then (etaMixDist J hη0 hη1).pmf (x, none, y') else 0) +
      ∑ u : U, ∑ y' : α, (if y' = y then (etaMixDist J hη0 hη1).pmf (x, some u, y') else 0)) =
      ∑ x : α, (etaMixDist J hη0 hη1).pmf (x, none, y) +
      ∑ x : α, ∑ u : U, (etaMixDist J hη0 hη1).pmf (x, some u, y) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hne; exact ite_eq_right hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hne; exact ite_eq_right hne
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have hnone : ∑ x : α, (etaMixDist J hη0 hη1).pmf (x, none, y) =
      η * (J.map (fun s => s.2.2)).pmf y := by
    change ∑ x : α, η * (J.map (fun s => s.1)).pmf x * (J.map (fun s => s.2.2)).pmf y = _
    rw [← Finset.sum_mul, ← Finset.mul_sum, (J.map _).sum_one, mul_one]
  have hsome : ∑ x : α, ∑ u : U, (etaMixDist J hη0 hη1).pmf (x, some u, y) =
      (1 - η) * (J.map (fun s => s.2.2)).pmf y := by
    change ∑ x : α, ∑ u : U, (1 - η) * J.pmf (x, u, y) = _
    simp_rw [← Finset.mul_sum]; congr 1; symm
    rw [probDist_map_pmf_t2, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hne; exact ite_eq_right hne
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hnone, hsome]; ring

private lemma etaMixDist_XU_pmf {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (a : α) (w : Option U) :
    ((etaMixDist J hη0 hη1).map (fun t => (t.1, t.2.1))).pmf (a, w) =
      match w with
      | none => η * (J.map (fun s => s.1)).pmf a
      | some u => (1 - η) * (J.map (fun s => (s.1, s.2.1))).pmf (a, u) := by
  rw [probDist_map_pmf_t2, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single w]
    · simp only [ite_true]
      cases w with
      | none =>
        change ∑ c : α, η * (J.map (fun s => s.1)).pmf a * (J.map (fun s => s.2.2)).pmf c =
          η * (J.map (fun s => s.1)).pmf a
        rw [← Finset.mul_sum, (J.map _).sum_one, mul_one]
      | some u =>
        change ∑ c : α, (1 - η) * J.pmf (a, u, c) = (1 - η) * (J.map (fun s => (s.1, s.2.1))).pmf (a, u)
        rw [← Finset.mul_sum]; congr 1; symm
        rw [probDist_map_pmf_t2, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single u]
          · simp
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro w' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma etaMixDist_YU_pmf {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (c : α) (w : Option U) :
    ((etaMixDist J hη0 hη1).map (fun t => (t.2.2, t.2.1))).pmf (c, w) =
      match w with
      | none => η * (J.map (fun s => s.2.2)).pmf c
      | some u => (1 - η) * (J.map (fun s => (s.2.2, s.2.1))).pmf (c, u) := by
  rw [probDist_map_pmf_t2, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have h1 : ∑ a : α, ∑ w' : Option U, ∑ c' : α,
      (if (c', w') = (c, w) then (etaMixDist J hη0 hη1).pmf (a, w', c') else 0) =
      ∑ a : α, (etaMixDist J hη0 hη1).pmf (a, w, c) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  trans ∑ a : α, (etaMixDist J hη0 hη1).pmf (a, w, c)
  · rw [← h1]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w' _ =>
      Finset.sum_congr rfl fun c' _ => by by_cases h : (c', w') = (c, w) <;> simp [h]
  cases w with
  | none =>
    change ∑ a : α, η * (J.map (fun s => s.1)).pmf a * (J.map (fun s => s.2.2)).pmf c =
      η * (J.map (fun s => s.2.2)).pmf c
    rw [← Finset.sum_mul, ← Finset.mul_sum, (J.map _).sum_one, mul_one]
  | some u =>
    change ∑ a : α, (1 - η) * J.pmf (a, u, c) = (1 - η) * (J.map (fun s => (s.2.2, s.2.1))).pmf (c, u)
    rw [← Finset.mul_sum]; congr 1; symm
    rw [probDist_map_pmf_t2, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma etaMixDist_isMarkovChain {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) (hMC : IsMarkovChain J)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    IsMarkovChain (etaMixDist J hη0 hη1) := by
  rw [isMarkovChain_iff_poly] at hMC ⊢
  intro x u' y
  have hU_pmf : ∀ w : Option U, ((etaMixDist J hη0 hη1).map (fun t => t.2.1)).pmf w =
      match w with | none => η | some u => (1 - η) * (J.map (fun t => t.2.1)).pmf u := by
    intro w
    have h1 : (etaMixDist J hη0 hη1).map (fun t => t.2.1) =
        ((etaMixDist J hη0 hη1).map (fun t => (t.1, t.2.1))).snd := by
      rw [probDist_snd_eq_map_t2, map_comp_eq]; rfl
    rw [h1]
    change ∑ a : α, ((etaMixDist J hη0 hη1).map (fun t => (t.1, t.2.1))).pmf (a, w) = _
    simp_rw [etaMixDist_XU_pmf]
    cases w with
    | none => rw [← Finset.mul_sum, (J.map _).sum_one, mul_one]
    | some u =>
      rw [← Finset.mul_sum]; congr 1
      have h2 : (J.map (fun t => (t.1, t.2.1))).snd = J.map (fun t => t.2.1) := by
        rw [probDist_snd_eq_map_t2, map_comp_eq]; rfl
      exact congrArg (fun d => d.pmf u) h2
  rw [hU_pmf u', etaMixDist_XU_pmf J hη0 hη1 x u', etaMixDist_YU_pmf J hη0 hη1 y u']
  cases u' with
  | none => change η * _ * _ * η = _; ring
  | some u =>
    change (1 - η) * J.pmf (x, u, y) * ((1 - η) * (J.map (fun t => t.2.1)).pmf u) =
      (1 - η) * (J.map (fun t => (t.1, t.2.1))).pmf (x, u) *
      ((1 - η) * (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u))
    have := hMC x u y
    calc (1 - η) * J.pmf (x, u, y) * ((1 - η) * (J.map (fun t => t.2.1)).pmf u)
        = (1 - η) ^ 2 * (J.pmf (x, u, y) * (J.map (fun t => t.2.1)).pmf u) := by ring
      _ = (1 - η) ^ 2 * ((J.map (fun t => (t.1, t.2.1))).pmf (x, u) *
            (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u)) := by rw [this]
      _ = _ := by ring

/-- Mutual information scaling under `η`-mixing with an independent `none` atom:
for `Q'` with `Q'(a, none) = η P_A(a)` and `Q'(a, some u) = (1 - η) Q(a, u)`,
`I(Q') = (1 - η) I(Q)`. -/
private lemma mutualInfo_etaMix_pair {α U : Type*} [Fintype α] [Fintype U]
    (Q : ProbDist (α × U)) (Q' : ProbDist (α × Option U)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hnone : ∀ a, Q'.pmf (a, none) = η * Q.fst.pmf a)
    (hsome : ∀ a u, Q'.pmf (a, some u) = (1 - η) * Q.pmf (a, u)) :
    mutualInfo Q' = (1 - η) * mutualInfo Q := by
  have hfst : Q'.fst = Q.fst := by
    apply probDist_ext_t2; intro a
    change ∑ w : Option U, Q'.pmf (a, w) = Q.fst.pmf a
    rw [Fintype.sum_option, hnone]
    simp_rw [hsome, ← Finset.mul_sum]
    change η * Q.fst.pmf a + (1 - η) * Q.fst.pmf a = Q.fst.pmf a; ring
  have hsnd_none : Q'.snd.pmf none = η := by
    change ∑ a : α, Q'.pmf (a, none) = η
    simp_rw [hnone, ← Finset.mul_sum, Q.fst.sum_one, mul_one]
  have hsnd_some : ∀ u, Q'.snd.pmf (some u) = (1 - η) * Q.snd.pmf u := by
    intro u; change ∑ a : α, Q'.pmf (a, some u) = _
    simp_rw [hsome, ← Finset.mul_sum]; rfl
  have hI' : mutualInfo Q' = klDivergence Q' (Q'.fst.prod Q'.snd) := by
    rw [mutualInfo_eq_klDivergence]
  have hI : mutualInfo Q = klDivergence Q (Q.fst.prod Q.snd) := by
    rw [mutualInfo_eq_klDivergence]
  rw [hI', hI]; unfold klDivergence
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option]
  rw [Finset.sum_add_distrib]
  have hzero : ∑ a : α, (if Q'.pmf (a, none) ≤ 0 then 0 else
      Q'.pmf (a, none) * log2 (Q'.pmf (a, none) / (Q'.fst.prod Q'.snd).pmf (a, none))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hnone]
    change (if η * Q.fst.pmf a ≤ 0 then 0 else
      η * Q.fst.pmf a * log2 (η * Q.fst.pmf a / (Q'.fst.pmf a * Q'.snd.pmf none))) = 0
    rw [hfst, hsnd_none]
    split_ifs with h0
    · rfl
    · have hne : η * Q.fst.pmf a ≠ 0 := (lt_of_not_ge h0).ne'
      have : η * Q.fst.pmf a / (Q.fst.pmf a * η) = 1 := by
        rw [mul_comm (Q.fst.pmf a) η, div_self hne]
      rw [this, log2_one_t2, mul_zero]
  rw [hzero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hsome]
  change (if (1 - η) * Q.pmf (a, u) ≤ 0 then 0 else
      (1 - η) * Q.pmf (a, u) * log2 ((1 - η) * Q.pmf (a, u) / (Q'.fst.pmf a * Q'.snd.pmf (some u)))) =
    (1 - η) * (if Q.pmf (a, u) ≤ 0 then 0 else
      Q.pmf (a, u) * log2 (Q.pmf (a, u) / (Q.fst.pmf a * Q.snd.pmf u)))
  rw [hfst, hsnd_some]
  by_cases h1 : 1 - η ≤ 0
  · have h10 : 1 - η = 0 := le_antisymm h1 (by linarith)
    simp [h10]
  · have h1_pos : 0 < 1 - η := lt_of_not_ge h1
    by_cases hq : Q.pmf (a, u) ≤ 0
    · have hq0 : Q.pmf (a, u) = 0 := le_antisymm hq (Q.nonneg _)
      simp [hq0]
    · have hq_pos : 0 < Q.pmf (a, u) := lt_of_not_ge hq
      have hmul : ¬ (1 - η) * Q.pmf (a, u) ≤ 0 := not_le.mpr (mul_pos h1_pos hq_pos)
      rw [ite_eq_right hmul, ite_eq_right hq]
      have hdiv : (1 - η) * Q.pmf (a, u) / (Q.fst.pmf a * ((1 - η) * Q.snd.pmf u)) =
          Q.pmf (a, u) / (Q.fst.pmf a * Q.snd.pmf u) := by
        have hre : Q.fst.pmf a * ((1 - η) * Q.snd.pmf u) = (1 - η) * (Q.fst.pmf a * Q.snd.pmf u) := by ring
        rw [hre, mul_div_mul_left _ _ h1_pos.ne']
      rw [hdiv]; ring

lemma etaMixDist_mutualInfo_X {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    mutualInfo ((etaMixDist J hη0 hη1).map (fun t => (t.1, t.2.1))) =
      (1 - η) * mutualInfo (J.map (fun t => (t.1, t.2.1))) := by
  apply mutualInfo_etaMix_pair _ _ hη0 hη1
  · intro a
    have hfst : (J.map (fun t => (t.1, t.2.1))).fst = J.map (fun t => t.1) := by
      rw [probDist_fst_eq_map_t2, map_comp_eq]; rfl
    rw [hfst]; exact etaMixDist_XU_pmf J hη0 hη1 a none
  · intro a u; exact etaMixDist_XU_pmf J hη0 hη1 a (some u)

lemma etaMixDist_mutualInfo_Y {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    mutualInfo ((etaMixDist J hη0 hη1).map (fun t => (t.2.2, t.2.1))) =
      (1 - η) * mutualInfo (J.map (fun t => (t.2.2, t.2.1))) := by
  apply mutualInfo_etaMix_pair _ _ hη0 hη1
  · intro c
    have hfst : (J.map (fun t => (t.2.2, t.2.1))).fst = J.map (fun t => t.2.2) := by
      rw [probDist_fst_eq_map_t2, map_comp_eq]; rfl
    rw [hfst]; exact etaMixDist_YU_pmf J hη0 hη1 c none
  · intro c u; exact etaMixDist_YU_pmf J hη0 hη1 c (some u)

lemma etaMixDist_expectDist {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) (d : α → α → ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    expectDist (etaMixDist J hη0 hη1) (fun t => d t.1 t.2.2) =
      (1 - η) * expectDist J (fun t => d t.1 t.2.2) +
      η * expectDist ((J.map (fun s => s.1)).prod (J.map (fun s => s.2.2))) (fun p => d p.1 p.2) := by
  unfold expectDist
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_option]
  have hsplit : ∑ x : α, (∑ y : α, (etaMixDist J hη0 hη1).pmf (x, none, y) * d x y +
      ∑ u : U, ∑ y : α, (etaMixDist J hη0 hη1).pmf (x, some u, y) * d x y) =
      (∑ x : α, ∑ u : U, ∑ y : α, (1 - η) * (J.pmf (x, u, y) * d x y)) +
      (∑ x : α, ∑ y : α, η * ((J.map (fun s => s.1)).pmf x * (J.map (fun s => s.2.2)).pmf y * d x y)) := by
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun y _ => by change (1 - η) * J.pmf (x, u, y) * d x y = _; ring
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        change η * (J.map (fun s => s.1)).pmf x * (J.map (fun s => s.2.2)).pmf y * d x y = _; ring
  rw [hsplit]
  simp_rw [← Finset.mul_sum]
  congr 1

/-! ### 2. `R = 0` Achievability (Both Normalized and Unnormalized Reverse KL) -/

/-- If `I(X; U) = 0` and `X - U - Y`, then `P_{X, Y} = P_X × P_Y`. -/
lemma xy_indep_of_mutualInfo_X_zero {α U : Type*} [Fintype α] [Fintype U]
    (J : ProbDist (α × U × α)) (hMC : IsMarkovChain J)
    (hIX : mutualInfo (J.map (fun t => (t.1, t.2.1))) = 0) :
    J.map (fun t => (t.1, t.2.2)) = (J.map (fun t => t.1)).prod (J.map (fun t => t.2.2)) := by
  have hXU_prod : J.map (fun t => (t.1, t.2.1)) =
      (J.map (fun t => t.1)).prod (J.map (fun t => t.2.1)) := by
    have hkl : klDivergence (J.map (fun t => (t.1, t.2.1)))
        ((J.map (fun t => (t.1, t.2.1))).fst.prod (J.map (fun t => (t.1, t.2.1))).snd) = 0 := by
      rw [← mutualInfo_eq_klDivergence]; exact hIX
    have hac : AbsCont (J.map (fun t => (t.1, t.2.1)))
        ((J.map (fun t => (t.1, t.2.1))).fst.prod (J.map (fun t => (t.1, t.2.1))).snd) := by
      rintro ⟨x, u⟩ h0
      change (J.map (fun t => (t.1, t.2.1))).fst.pmf x *
        (J.map (fun t => (t.1, t.2.1))).snd.pmf u = 0 at h0
      rcases mul_eq_zero.mp h0 with hx | hu
      · have hle : (J.map (fun t => (t.1, t.2.1))).pmf (x, u) ≤
            (J.map (fun t => (t.1, t.2.1))).fst.pmf x :=
          Finset.single_le_sum (fun b _ => (J.map _).nonneg (x, b)) (Finset.mem_univ u)
        exact le_antisymm (hle.trans hx.le) ((J.map _).nonneg (x, u))
      · have hle : (J.map (fun t => (t.1, t.2.1))).pmf (x, u) ≤
            (J.map (fun t => (t.1, t.2.1))).snd.pmf u :=
          Finset.single_le_sum (fun a _ => (J.map _).nonneg (a, u)) (Finset.mem_univ x)
        exact le_antisymm (hle.trans hu.le) ((J.map _).nonneg (x, u))
    have heq := (klDivergence_eq_zero_iff _ _ hac).mp hkl
    have hfst : (J.map (fun t => (t.1, t.2.1))).fst = J.map (fun t => t.1) := by
      rw [probDist_fst_eq_map_t2, map_comp_eq]; rfl
    have hsnd : (J.map (fun t => (t.1, t.2.1))).snd = J.map (fun t => t.2.1) := by
      rw [probDist_snd_eq_map_t2, map_comp_eq]; rfl
    rwa [hfst, hsnd] at heq
  rw [isMarkovChain_iff_poly] at hMC
  apply probDist_ext_t2; rintro ⟨x, y⟩
  have hsum : (J.map (fun t => (t.1, t.2.2))).pmf (x, y) = ∑ u : U, J.pmf (x, u, y) := by
    unfold ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have hterm : ∀ u : U, J.pmf (x, u, y) =
      (J.map (fun t => t.1)).pmf x * (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u) := by
    intro u
    by_cases hu : (J.map (fun t => t.2.1)).pmf u = 0
    · have hj0 : J.pmf (x, u, y) = 0 := by
        have hle : J.pmf (x, u, y) ≤ (J.map (fun t => t.2.1)).pmf u := by
          unfold ProbDist.map; dsimp only
          have h1 : J.pmf (x, u, y) ≤ ∑ t : α × U × α, if t.2.1 = u then J.pmf t else 0 := by
            calc J.pmf (x, u, y)
                = if (x, u, y).2.1 = u then J.pmf (x, u, y) else 0 := by simp
              _ ≤ _ := Finset.single_le_sum (f := fun t : α × U × α => if t.2.1 = u then J.pmf t else 0)
                  (fun t _ => by split_ifs <;> [exact J.nonneg t; exact le_rfl]) (Finset.mem_univ _)
          exact h1.trans (Finset.sum_le_sum fun t _ => by by_cases h : t.2.1 = u <;> simp [h])
        exact le_antisymm (hle.trans hu.le) (J.nonneg _)
      have hyu0 : (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u) = 0 := by
        have hle : (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u) ≤ (J.map (fun t => t.2.1)).pmf u := by
          have hs : (J.map (fun t => (t.2.2, t.2.1))).snd = J.map (fun t => t.2.1) := by
            rw [probDist_snd_eq_map_t2, map_comp_eq]; rfl
          rw [← hs]
          exact Finset.single_le_sum (fun b _ => (J.map _).nonneg (b, u)) (Finset.mem_univ y)
        exact le_antisymm (hle.trans hu.le) ((J.map _).nonneg _)
      rw [hj0, hyu0, mul_zero]
    · have hmc := hMC x u y
      have hxu := congrArg (fun d => d.pmf (x, u)) hXU_prod
      change (J.map (fun t => (t.1, t.2.1))).pmf (x, u) =
        (J.map (fun t => t.1)).pmf x * (J.map (fun t => t.2.1)).pmf u at hxu
      rw [hxu] at hmc
      exact mul_right_cancel₀ hu (by linarith)
  simp_rw [hterm, ← Finset.mul_sum]
  change (J.map (fun t => t.1)).pmf x * (J.map (fun t => (t.2.2, t.2.1))).fst.pmf y =
    (J.map (fun t => t.1)).pmf x * (J.map (fun t => t.2.2)).pmf y
  have hfstY : (J.map (fun t => (t.2.2, t.2.1))).fst = J.map (fun t => t.2.2) := by
    rw [probDist_fst_eq_map_t2, map_comp_eq]; rfl
  rw [hfstY]

/-- Constant-output `DmsCode` outputting `iidDist PY (n + 1)` independently of `X^n`, `M`, `K`. -/
noncomputable def constOutputDmsCode {α : Type*} [Fintype α]
    (PY : ProbDist α) (n : ℕ) {R Rc : ℝ} (hR : 0 ≤ R) :
    DmsCode α (n + 1) R Rc ⊤ where
  M := floorPow2 (n + 1) R
  hM_pos := floorPow2_pos (n + 1) hR
  hM_le := le_rfl
  enc _ :=
    letI : Nonempty (Fin (floorPow2 (n + 1) R)) := ⟨⟨0, floorPow2_pos _ hR⟩⟩
    ProbDist.uniform
  dec _ := iidDist PY (n + 1)
  hRd _ h _ := absurd h WithTop.top_ne_coe

lemma constOutputDmsCode_outputDist {α : Type*} [Fintype α]
    (P PY : ProbDist α) (n : ℕ) {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    (constOutputDmsCode PY n (R := R) (Rc := Rc) hR).outputDist P hRc = iidDist PY (n + 1) := by
  apply probDist_ext_t2; intro y
  unfold DmsCode.outputDist DmsCode.jointLaw ProbDist.map; dsimp only
  rw [Fintype.sum_prod_type]
  have hK_ne : ((floorPow2 (n + 1) Rc : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (floorPow2_pos (n + 1) hRc).ne'
  have h1 : ∀ x : Fin (n + 1) → α,
      ∑ ly : (Fin (floorPow2 (n + 1) R) × Fin (floorPow2 (n + 1) Rc)) × (Fin (n + 1) → α),
        (if ly.2 = y then (iidDist P (n + 1)).pmf x * (1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ)) *
          ((constOutputDmsCode PY n hR).enc (x, ly.1.2)).pmf ly.1.1 * (iidDist PY (n + 1)).pmf ly.2 else 0) =
      (iidDist P (n + 1)).pmf x * (iidDist PY (n + 1)).pmf y := by
    intro x
    rw [Fintype.sum_prod_type]
    have hinner : ∀ l : Fin (floorPow2 (n + 1) R) × Fin (floorPow2 (n + 1) Rc),
        ∑ y' : Fin (n + 1) → α,
          (if y' = y then (iidDist P (n + 1)).pmf x * (1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ)) *
            ((constOutputDmsCode PY n hR).enc (x, l.2)).pmf l.1 * (iidDist PY (n + 1)).pmf y' else 0) =
        (iidDist P (n + 1)).pmf x * (iidDist PY (n + 1)).pmf y *
          ((1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ)) * ((constOutputDmsCode PY n hR).enc (x, l.2)).pmf l.1) := by
      intro l; rw [Finset.sum_eq_single y]
      · simp; ring
      · intro y' _ hne; exact ite_eq_right hne
      · intro h; exact absurd (Finset.mem_univ _) h
    refine (Finset.sum_congr rfl fun l _ => hinner l).trans ?_
    rw [← Finset.mul_sum]
    have hsum1 : ∑ l : Fin (floorPow2 (n + 1) R) × Fin (floorPow2 (n + 1) Rc),
        (1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ)) * ((constOutputDmsCode PY n hR).enc (x, l.2)).pmf l.1 = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner2 : ∀ k : Fin (floorPow2 (n + 1) Rc),
          ∑ m : Fin (floorPow2 (n + 1) R),
            (1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ)) * ((constOutputDmsCode PY n hR).enc (x, k)).pmf m =
          1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ) := fun k => by
        rw [← Finset.mul_sum Finset.univ (fun m : Fin (floorPow2 (n + 1) R) =>
          ((constOutputDmsCode PY n hR).enc (x, k)).pmf m) (1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ))]
        have h1s : ∑ m : Fin (floorPow2 (n + 1) R), ((constOutputDmsCode PY n hR).enc (x, k)).pmf m = 1 :=
          ((constOutputDmsCode PY n hR).enc (x, k)).sum_one
        rw [h1s, mul_one]
      refine (Finset.sum_congr rfl fun k _ => hinner2 k).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK_ne]
    rw [hsum1, mul_one]
  refine (Finset.sum_congr rfl fun x _ => (Finset.sum_congr rfl fun ly _ => by
    by_cases hy : ly.2 = y <;> simp [hy, constOutputDmsCode]).trans (h1 x)).trans ?_
  rw [← Finset.sum_mul, (iidDist P (n + 1)).sum_one, one_mul]

lemma constOutputDmsCode_distortion {α : Type*} [Fintype α]
    (P PY : ProbDist α) (d : α → α → ℝ) (n : ℕ) {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    (constOutputDmsCode PY n (R := R) (Rc := Rc) hR).distortion P d hRc =
      expectDist (P.prod PY) (fun p => d p.1 p.2) := by
  unfold DmsCode.distortion expectDist
  have hK_ne : ((floorPow2 (n + 1) Rc : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (floorPow2_pos (n + 1) hRc).ne'
  have hxy : ((constOutputDmsCode PY n (R := R) (Rc := Rc) hR).jointLaw P hRc).map
      (fun t => (t.1, t.2.2)) = (iidDist P (n + 1)).prod (iidDist PY (n + 1)) := by
    apply probDist_ext_t2; rintro ⟨x, y⟩
    unfold DmsCode.jointLaw ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type]
      have h1 : ∀ l : Fin (floorPow2 (n + 1) R) × Fin (floorPow2 (n + 1) Rc),
          ∑ y' : Fin (n + 1) → α,
            (if (x, y') = (x, y) then (iidDist P (n + 1)).pmf x * (1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ)) *
              ((constOutputDmsCode PY n hR).enc (x, l.2)).pmf l.1 * (iidDist PY (n + 1)).pmf y' else 0) =
          (iidDist P (n + 1)).pmf x * (iidDist PY (n + 1)).pmf y *
            ((1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ)) * ((constOutputDmsCode PY n hR).enc (x, l.2)).pmf l.1) := by
        intro l; rw [Finset.sum_eq_single y]
        · simp; ring
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine (Finset.sum_congr rfl fun l _ => (Finset.sum_congr rfl fun y' _ => by
        by_cases hy : (x, y') = (x, y) <;> simp [hy, constOutputDmsCode]).trans (h1 l)).trans ?_
      let a : ℝ := (iidDist P (n + 1)).pmf x * (iidDist PY (n + 1)).pmf y
      let g : Fin (floorPow2 (n + 1) R) × Fin (floorPow2 (n + 1) Rc) → ℝ :=
        fun l => (1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ)) * ((constOutputDmsCode PY n hR).enc (x, l.2)).pmf l.1
      change ∑ l, a * g l = a
      rw [← Finset.mul_sum]
      have hsum1 : ∑ l : Fin (floorPow2 (n + 1) R) × Fin (floorPow2 (n + 1) Rc), g l = 1 := by
        dsimp only [g]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hinner2 : ∀ k : Fin (floorPow2 (n + 1) Rc),
            ∑ m : Fin (floorPow2 (n + 1) R),
              (1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ)) * ((constOutputDmsCode PY n hR).enc (x, k)).pmf m =
            1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ) := fun k => by
          rw [← Finset.mul_sum Finset.univ (fun m : Fin (floorPow2 (n + 1) R) =>
            ((constOutputDmsCode PY n hR).enc (x, k)).pmf m) (1 / ((floorPow2 (n + 1) Rc : ℕ) : ℝ))]
          have h1s : ∑ m : Fin (floorPow2 (n + 1) R), ((constOutputDmsCode PY n hR).enc (x, k)).pmf m = 1 :=
            ((constOutputDmsCode PY n hR).enc (x, k)).sum_one
          rw [h1s, mul_one]
        refine (Finset.sum_congr rfl fun k _ => hinner2 k).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hK_ne]
      rw [hsum1, mul_one]
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrewrite : expectDist ((constOutputDmsCode PY n hR).jointLaw P hRc)
        (fun t => ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)) =
      expectDist ((iidDist P (n + 1)).prod (iidDist PY (n + 1)))
        (fun p => ∑ i : Fin (n + 1), d (p.1 i) (p.2 i)) := by
    rw [← hxy]
    exact (expectDist_map_t2 ((constOutputDmsCode PY n hR).jointLaw P hRc)
      (fun t => (t.1, t.2.2)) (fun p => ∑ i : Fin (n + 1), d (p.1 i) (p.2 i))).symm
  change (1 / ((n + 1 : ℕ) : ℝ)) * expectDist ((constOutputDmsCode PY n hR).jointLaw P hRc)
    (fun t => ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)) = _
  rw [hrewrite]; unfold expectDist
  have hsum_i : ∑ p : (Fin (n + 1) → α) × (Fin (n + 1) → α),
      ((iidDist P (n + 1)).prod (iidDist PY (n + 1))).pmf p * (∑ i : Fin (n + 1), d (p.1 i) (p.2 i)) =
      ∑ i : Fin (n + 1), ∑ p : (Fin (n + 1) → α) × (Fin (n + 1) → α),
        ((iidDist P (n + 1)).prod (iidDist PY (n + 1))).pmf p * d (p.1 i) (p.2 i) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hsum_i]
  have hcoord : ∀ i : Fin (n + 1),
      ∑ p : (Fin (n + 1) → α) × (Fin (n + 1) → α),
        ((iidDist P (n + 1)).prod (iidDist PY (n + 1))).pmf p * d (p.1 i) (p.2 i) =
      ∑ q : α × α, (P.prod PY).pmf q * d q.1 q.2 := by
    intro i
    have hm := expectDist_map_t2 ((iidDist P (n + 1)).prod (iidDist PY (n + 1)))
      (fun p => (p.1 i, p.2 i)) (fun q => d q.1 q.2)
    have hmarg : ((iidDist P (n + 1)).prod (iidDist PY (n + 1))).map (fun p => (p.1 i, p.2 i)) =
        P.prod PY := by
      apply probDist_ext_t2; rintro ⟨a, b⟩
      unfold ProbDist.map; dsimp only
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : Fin (n + 1) → α,
          ∑ y : Fin (n + 1) → α,
            (if (x i, y i) = (a, b) then (iidDist P (n + 1)).pmf x * (iidDist PY (n + 1)).pmf y else 0) =
          (if x i = a then (iidDist P (n + 1)).pmf x else 0) *
            (∑ y : Fin (n + 1) → α, if y i = b then (iidDist PY (n + 1)).pmf y else 0) := by
        intro x
        by_cases hx : x i = a
        · simp only [hx, ite_true, Prod.mk.injEq, true_and, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        · simp only [hx, ite_false, Prod.mk.injEq, false_and, zero_mul]
          exact Finset.sum_const_zero
      refine (Finset.sum_congr rfl fun x _ => (Finset.sum_congr rfl fun y _ => by
        by_cases h : (x i, y i) = (a, b) <;> simp [h, ProbDist.prod]).trans (h1 x)).trans ?_
      rw [← Finset.sum_mul]
      have hP_i : ∑ x : Fin (n + 1) → α, (if x i = a then (iidDist P (n + 1)).pmf x else 0) = P.pmf a := by
        have := congrArg (fun d => d.pmf a) (iidDist_map_coord_t2 P (n + 1) i)
        exact (Finset.sum_congr rfl fun x _ => by by_cases h : x i = a <;> simp [h]).trans this
      have hPY_i : ∑ y : Fin (n + 1) → α, (if y i = b then (iidDist PY (n + 1)).pmf y else 0) = PY.pmf b := by
        have := congrArg (fun d => d.pmf b) (iidDist_map_coord_t2 PY (n + 1) i)
        exact (Finset.sum_congr rfl fun y _ => by by_cases h : y i = b <;> simp [h]).trans this
      rw [hP_i, hPY_i]; rfl
    rw [hmarg] at hm; exact hm.symm
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn_pos]

/-- `R = 0` achievability for normalized reverse KL. -/
theorem dms_rkl_achievability_R0 {α U : Type*} [Fintype α] [Fintype U]
    (P : ProbDist α) (d : α → α → ℝ) {Rc Pper : ℝ} (hRc : 0 ≤ Rc)
    (J : ProbDist (α × U × α))
    (hX : J.map (fun t => t.1) = P)
    (hMC : IsMarkovChain J)
    (hac : AbsCont (J.map (fun t => t.2.2)) P)
    (hIX : mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤ 0)
    (hP : klDivergence (J.map (fun t => t.2.2)) P +
      max (mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (0 + Rc)) 0 ≤ Pper) :
    DmsAchievable P d (dmsPerRKL P) 0 Rc ⊤ hRc (expectDist J (fun t => d t.1 t.2.2)) Pper := by
  have hIX0 : mutualInfo (J.map (fun t => (t.1, t.2.1))) = 0 :=
    le_antisymm hIX (mutualInfo_nonneg _)
  have hXY := xy_indep_of_mutualInfo_X_zero J hMC hIX0
  rw [hX] at hXY
  let PY := J.map (fun t => t.2.2)
  have hD_eq : expectDist J (fun t => d t.1 t.2.2) = expectDist (P.prod PY) (fun p => d p.1 p.2) := by
    have := expectDist_map_t2 J (fun t => (t.1, t.2.2)) (fun p => d p.1 p.2)
    rw [hXY] at this; exact this.symm
  have hKL_le : klDivergence PY P ≤ Pper := by
    have hnn : 0 ≤ max (mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (0 + Rc)) 0 := le_max_right _ _
    linarith
  refine ⟨fun n => constOutputDmsCode PY n le_rfl, ?_, ?_⟩
  · apply limsup_le_of_eventually_le
    filter_upwards with n
    rw [constOutputDmsCode_distortion, hD_eq]
  · apply limsup_le_of_eventually_le
    filter_upwards with n
    unfold dmsPerRKL
    rw [constOutputDmsCode_outputDist]
    have haci : AbsCont (iidDist PY (n + 1)) (iidDist P (n + 1)) := by
      intro y hy
      rw [iidDist] at hy ⊢; dsimp only at hy ⊢
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hac (y i) hi)
    rw [ite_eq_left haci, klDivergence_iidDist_t2 _ _ (n + 1) hac]
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : (1 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * klDivergence PY P) =
        klDivergence PY P := by field_simp [hn_ne]
    rw [heq]; exact_mod_cast hKL_le

/-- `R = 0` achievability for unnormalized reverse KL at `P = 0`. -/
theorem dms_urkl_achievability_R0 {α U : Type*} [Fintype α] [Fintype U]
    (P : ProbDist α) (d : α → α → ℝ) {Rc : ℝ} (hRc : 0 ≤ Rc)
    (J : ProbDist (α × U × α))
    (hX : J.map (fun t => t.1) = P)
    (hMC : IsMarkovChain J)
    (hac : AbsCont (J.map (fun t => t.2.2)) P)
    (hIX : mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤ 0)
    (hP : klDivergence (J.map (fun t => t.2.2)) P +
      max (mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (0 + Rc)) 0 ≤ 0) :
    DmsAchievable P d (dmsPerURKL P) 0 Rc ⊤ hRc (expectDist J (fun t => d t.1 t.2.2)) 0 := by
  have hIX0 : mutualInfo (J.map (fun t => (t.1, t.2.1))) = 0 :=
    le_antisymm hIX (mutualInfo_nonneg _)
  have hXY := xy_indep_of_mutualInfo_X_zero J hMC hIX0
  rw [hX] at hXY
  let PY := J.map (fun t => t.2.2)
  have hD_eq : expectDist J (fun t => d t.1 t.2.2) = expectDist (P.prod PY) (fun p => d p.1 p.2) := by
    have := expectDist_map_t2 J (fun t => (t.1, t.2.2)) (fun p => d p.1 p.2)
    rw [hXY] at this; exact this.symm
  have hKL0 : klDivergence PY P = 0 := by
    have hnn1 : 0 ≤ klDivergence PY P := klDivergence_nonneg PY P hac
    have hnn2 : 0 ≤ max (mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (0 + Rc)) 0 := le_max_right _ _
    linarith
  refine ⟨fun n => constOutputDmsCode PY n le_rfl, ?_, ?_⟩
  · apply limsup_le_of_eventually_le
    filter_upwards with n
    rw [constOutputDmsCode_distortion, hD_eq]
  · apply limsup_le_of_eventually_le
    filter_upwards with n
    unfold dmsPerURKL
    rw [constOutputDmsCode_outputDist]
    have haci : AbsCont (iidDist PY (n + 1)) (iidDist P (n + 1)) := by
      intro y hy
      rw [iidDist] at hy ⊢; dsimp only at hy ⊢
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hac (y i) hi)
    rw [ite_eq_left haci, klDivergence_iidDist_t2 _ _ (n + 1) hac, hKL0, mul_zero]

/-! ### 3. Likelihood Encoder, Shared-Channel TV Transfer, and KL/Distortion Transfer -/

/-- Sub-codebook slice for a fixed shared-randomness seed `k : Fin K`. -/
def subCodebook {U' : Type*} {m M K : ℕ} (c : Fin (M * K) → (Fin m → U')) (k : Fin K) :
    Fin M → (Fin m → U') :=
  fun i => c (finProdFinEquiv (i, k))

/-- Likelihood encoder `DmsCode` built from a deterministic codebook `c : Fin (M * K) → (Fin m → U')`
and channels `WX`, `WY : Channel U' α`. -/
noncomputable def likelihoodDmsCode {α U' : Type*} [Fintype α] [Fintype U']
    (WX WY : Channel U' α) (m : ℕ) {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    (c : Fin (floorPow2 m R * floorPow2 m Rc) → (Fin m → U')) :
    DmsCode α m R Rc ⊤ where
  M := floorPow2 m R
  hM_pos := floorPow2_pos m hR
  hM_le := le_rfl
  enc p :=
    let M := floorPow2 m R
    let hM : 0 < M := floorPow2_pos m hR
    let G := codebookMixture hM (iidChannel WX m) (subCodebook c p.2)
    if hG : G.pmf p.1 = 0 then
      letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      ProbDist.uniform
    else
      { pmf := fun i => (1 / (M : ℝ)) * (iidChannel WX m (subCodebook c p.2 i)).pmf p.1 / G.pmf p.1
        nonneg := fun i => div_nonneg (mul_nonneg (by positivity) ((iidChannel WX m _).nonneg p.1)) (G.nonneg p.1)
        sum_one := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
          have hGeq : G.pmf p.1 = (1 / (M : ℝ)) * ∑ i : Fin M, (iidChannel WX m (subCodebook c p.2 i)).pmf p.1 := rfl
          rw [← hGeq, div_self hG] }
  dec p := iidChannel WY m (subCodebook c p.2 p.1)
  hRd _ h _ := absurd h WithTop.top_ne_coe

/-- Idealized (reverse-sampled) joint distribution `Q_c` on
`(Fin m → α) × (Fin M × Fin K) × (Fin m → α)` for codebook `c`. -/
noncomputable def idealJoint {α U' : Type*} [Fintype α] [Fintype U']
    (WX WY : Channel U' α) (m : ℕ) {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    (c : Fin (floorPow2 m R * floorPow2 m Rc) → (Fin m → U')) :
    ProbDist ((Fin m → α) × (Fin (floorPow2 m R) × Fin (floorPow2 m Rc)) × (Fin m → α)) where
  pmf t :=
    (1 / ((floorPow2 m R : ℕ) : ℝ)) * (1 / ((floorPow2 m Rc : ℕ) : ℝ)) *
      (iidChannel WX m (subCodebook c t.2.1.2 t.2.1.1)).pmf t.1 *
      (iidChannel WY m (subCodebook c t.2.1.2 t.2.1.1)).pmf t.2.2
  nonneg t := by
    have hM := floorPow2_pos m hR
    have hK := floorPow2_pos m hRc
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      ((iidChannel WX m _).nonneg _)) ((iidChannel WY m _).nonneg _)
  sum_one := by
    have hM : ((floorPow2 m R : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (floorPow2_pos m hR).ne'
    have hK : ((floorPow2 m Rc : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (floorPow2_pos m hRc).ne'
    rw [Fintype.sum_prod_type]
    have hstep : ∀ x : Fin m → α,
        ∑ ly : (Fin (floorPow2 m R) × Fin (floorPow2 m Rc)) × (Fin m → α),
          (1 / ((floorPow2 m R : ℕ) : ℝ)) * (1 / ((floorPow2 m Rc : ℕ) : ℝ)) *
            (iidChannel WX m (subCodebook c ly.1.2 ly.1.1)).pmf x *
            (iidChannel WY m (subCodebook c ly.1.2 ly.1.1)).pmf ly.2 =
        ∑ l : Fin (floorPow2 m R) × Fin (floorPow2 m Rc),
          (1 / ((floorPow2 m R : ℕ) : ℝ)) * (1 / ((floorPow2 m Rc : ℕ) : ℝ)) *
            (iidChannel WX m (subCodebook c l.2 l.1)).pmf x := fun x => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => by
        dsimp only
        rw [← Finset.mul_sum, (iidChannel WY m _).sum_one, mul_one]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hstep2 : ∀ l : Fin (floorPow2 m R) × Fin (floorPow2 m Rc),
        ∑ x : Fin m → α,
          (1 / ((floorPow2 m R : ℕ) : ℝ)) * (1 / ((floorPow2 m Rc : ℕ) : ℝ)) *
            (iidChannel WX m (subCodebook c l.2 l.1)).pmf x =
        (1 / ((floorPow2 m R : ℕ) : ℝ)) * (1 / ((floorPow2 m Rc : ℕ) : ℝ)) := fun l => by
      rw [← Finset.mul_sum, (iidChannel WX m _).sum_one, mul_one]
    refine (Finset.sum_congr rfl fun l _ => hstep2 l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp [hM, hK]

/-- The Y-marginal of `idealJoint` is the full codebook mixture over all `M * K` codewords. -/
lemma idealJoint_outputDist {α U' : Type*} [Fintype α] [Fintype U']
    (WX WY : Channel U' α) (m : ℕ) {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    (c : Fin (floorPow2 m R * floorPow2 m Rc) → (Fin m → U')) :
    (idealJoint WX WY m hR hRc c).map (fun t => t.2.2) =
      codebookMixture (Nat.mul_pos (floorPow2_pos m hR) (floorPow2_pos m hRc))
        (iidChannel WY m) c := by
  apply probDist_ext_t2; intro y
  unfold ProbDist.map; dsimp only
  rw [Fintype.sum_prod_type]
  have houter : ∀ x : Fin m → α,
      ∑ ly : (Fin (floorPow2 m R) × Fin (floorPow2 m Rc)) × (Fin m → α),
        (if ly.2 = y then (idealJoint WX WY m hR hRc c).pmf (x, ly) else 0) =
      ∑ l : Fin (floorPow2 m R) × Fin (floorPow2 m Rc),
        (idealJoint WX WY m hR hRc c).pmf (x, l, y) := fun x => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hne; exact ite_eq_right hne
    · intro h; exact absurd (Finset.mem_univ _) h
  refine (Finset.sum_congr rfl fun x _ => (Finset.sum_congr rfl fun ly _ => by
    by_cases hy : ly.2 = y <;> simp [hy]).trans (houter x)).trans ?_
  rw [Finset.sum_comm]
  have hsum : ∑ l : Fin (floorPow2 m R) × Fin (floorPow2 m Rc),
      ∑ x : Fin m → α, (idealJoint WX WY m hR hRc c).pmf (x, l, y) =
      ∑ l : Fin (floorPow2 m R) × Fin (floorPow2 m Rc),
        (1 / ((floorPow2 m R : ℕ) : ℝ)) * (1 / ((floorPow2 m Rc : ℕ) : ℝ)) *
          (iidChannel WY m (subCodebook c l.2 l.1)).pmf y := by
    refine Finset.sum_congr rfl fun l _ => ?_
    change ∑ x : Fin m → α, (1 / ((floorPow2 m R : ℕ) : ℝ)) * (1 / ((floorPow2 m Rc : ℕ) : ℝ)) *
        (iidChannel WX m (subCodebook c l.2 l.1)).pmf x *
        (iidChannel WY m (subCodebook c l.2 l.1)).pmf y = _
    have hre : ∀ x, (1 / ((floorPow2 m R : ℕ) : ℝ)) * (1 / ((floorPow2 m Rc : ℕ) : ℝ)) *
        (iidChannel WX m (subCodebook c l.2 l.1)).pmf x *
        (iidChannel WY m (subCodebook c l.2 l.1)).pmf y =
        (1 / ((floorPow2 m R : ℕ) : ℝ)) * (1 / ((floorPow2 m Rc : ℕ) : ℝ)) *
        (iidChannel WY m (subCodebook c l.2 l.1)).pmf y *
        (iidChannel WX m (subCodebook c l.2 l.1)).pmf x := fun _ => by ring
    simp_rw [hre, ← Finset.mul_sum, (iidChannel WX m _).sum_one, mul_one]
  rw [hsum]
  change _ = (1 / (((floorPow2 m R * floorPow2 m Rc : ℕ) : ℝ))) *
    ∑ j : Fin (floorPow2 m R * floorPow2 m Rc), (iidChannel WY m (c j)).pmf y
  rw [← Finset.mul_sum]
  have heq : ∑ l : Fin (floorPow2 m R) × Fin (floorPow2 m Rc),
      (iidChannel WY m (subCodebook c l.2 l.1)).pmf y =
      ∑ j : Fin (floorPow2 m R * floorPow2 m Rc), (iidChannel WY m (c j)).pmf y :=
    Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)
  rw [heq, Nat.cast_mul]; ring

/-- Shared-channel TV identity between the actual likelihood-encoder joint law and `idealJoint`. -/
lemma tvDistance_likelihoodCode_idealJoint {α U' : Type*} [Fintype α] [Fintype U']
    (P : ProbDist α) (WX WY : Channel U' α) (m : ℕ) {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    (c : Fin (floorPow2 m R * floorPow2 m Rc) → (Fin m → U')) :
    tvDistance ((likelihoodDmsCode WX WY m hR hRc c).jointLaw P hRc)
      (idealJoint WX WY m hR hRc c) =
      (1 / ((floorPow2 m Rc : ℕ) : ℝ)) * ∑ k : Fin (floorPow2 m Rc),
        tvDistance (iidDist P m)
          (codebookMixture (floorPow2_pos m hR) (iidChannel WX m) (subCodebook c k)) := by
  let M := floorPow2 m R
  let K := floorPow2 m Rc
  have hM : 0 < M := floorPow2_pos m hR
  have hK : 0 < K := floorPow2_pos m hRc
  let G : Fin K → ProbDist (Fin m → α) := fun k =>
    codebookMixture hM (iidChannel WX m) (subCodebook c k)
  unfold tvDistance
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum_eq : ∑ t : (Fin m → α) × (Fin M × Fin K) × (Fin m → α),
      |((likelihoodDmsCode WX WY m hR hRc c).jointLaw P hRc).pmf t -
        (idealJoint WX WY m hR hRc c).pmf t| =
      (1 / (K : ℝ)) * ∑ k : Fin K, ∑ x : Fin m → α,
        |(iidDist P m).pmf x - (G k).pmf x| := by
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ x : Fin m → α,
        ∑ ly : (Fin M × Fin K) × (Fin m → α),
          |((likelihoodDmsCode WX WY m hR hRc c).jointLaw P hRc).pmf (x, ly) -
            (idealJoint WX WY m hR hRc c).pmf (x, ly)| =
        ∑ k : Fin K, ∑ i : Fin M, ∑ y : Fin m → α,
          |((likelihoodDmsCode WX WY m hR hRc c).jointLaw P hRc).pmf (x, (i, k), y) -
            (idealJoint WX WY m hR hRc c).pmf (x, (i, k), y)| := fun x => by
      let f : (Fin M × Fin K) × (Fin m → α) → ℝ := fun ly =>
        |((likelihoodDmsCode WX WY m hR hRc c).jointLaw P hRc).pmf (x, ly) -
          (idealJoint WX WY m hR hRc c).pmf (x, ly)|
      change ∑ ly, f ly = ∑ k, ∑ i, ∑ y, f ((i, k), y)
      rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type (f := fun l : Fin M × Fin K => ∑ y, f (l, y))]
      exact Finset.sum_comm
    refine (Finset.sum_congr rfl fun x _ => hsplit x).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfactor : ∀ i y,
        ((likelihoodDmsCode WX WY m hR hRc c).jointLaw P hRc).pmf (x, (i, k), y) -
          (idealJoint WX WY m hR hRc c).pmf (x, (i, k), y) =
        (1 / (K : ℝ)) * ((iidDist P m).pmf x - (G k).pmf x) *
          (((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).pmf i *
            (iidChannel WY m (subCodebook c k i)).pmf y) := by
      intro i y
      change (iidDist P m).pmf x * (1 / (K : ℝ)) *
          ((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).pmf i *
          (iidChannel WY m (subCodebook c k i)).pmf y -
        (1 / (M : ℝ)) * (1 / (K : ℝ)) *
          (iidChannel WX m (subCodebook c k i)).pmf x *
          (iidChannel WY m (subCodebook c k i)).pmf y = _
      by_cases hG0 : (G k).pmf x = 0
      · have hwx0 : (iidChannel WX m (subCodebook c k i)).pmf x = 0 := by
          have hle : (1 / (M : ℝ)) * (iidChannel WX m (subCodebook c k i)).pmf x ≤ (G k).pmf x := by
            change _ ≤ (1 / (M : ℝ)) * ∑ j : Fin M, (iidChannel WX m (subCodebook c k j)).pmf x
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j _ => (iidChannel WX m _).nonneg x) (Finset.mem_univ i))
              (by positivity)
          have h1 : (1 / (M : ℝ)) * (iidChannel WX m (subCodebook c k i)).pmf x = 0 :=
            le_antisymm (hle.trans hG0.le) (mul_nonneg (by positivity) ((iidChannel WX m _).nonneg x))
          have hMpos : (1 / (M : ℝ)) ≠ 0 := by positivity
          exact (mul_eq_zero.mp h1).resolve_left hMpos
        rw [hG0, hwx0]; ring
      · have henc : ((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).pmf i =
            (1 / (M : ℝ)) * (iidChannel WX m (subCodebook c k i)).pmf x / (G k).pmf x := by
          unfold likelihoodDmsCode; dsimp only
          rw [dif_neg hG0]
        rw [henc]
        have hmul : (G k).pmf x * ((1 / (M : ℝ)) * (iidChannel WX m (subCodebook c k i)).pmf x / (G k).pmf x) =
            (1 / (M : ℝ)) * (iidChannel WX m (subCodebook c k i)).pmf x := mul_div_cancel₀ _ hG0
        calc (iidDist P m).pmf x * (1 / (K : ℝ)) *
              ((1 / (M : ℝ)) * (iidChannel WX m (subCodebook c k i)).pmf x / (G k).pmf x) *
              (iidChannel WY m (subCodebook c k i)).pmf y -
            1 / (M : ℝ) * (1 / (K : ℝ)) * (iidChannel WX m (subCodebook c k i)).pmf x *
              (iidChannel WY m (subCodebook c k i)).pmf y
            = (1 / (K : ℝ)) * (iidDist P m).pmf x *
                ((1 / (M : ℝ)) * (iidChannel WX m (subCodebook c k i)).pmf x / (G k).pmf x) *
                (iidChannel WY m (subCodebook c k i)).pmf y -
              (1 / (K : ℝ)) * ((G k).pmf x * ((1 / (M : ℝ)) *
                (iidChannel WX m (subCodebook c k i)).pmf x / (G k).pmf x)) *
                (iidChannel WY m (subCodebook c k i)).pmf y := by rw [hmul]; ring
          _ = _ := by ring
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by rw [hfactor i y]).trans ?_
    have habs : ∀ i y,
        |(1 / (K : ℝ)) * ((iidDist P m).pmf x - (G k).pmf x) *
          (((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).pmf i *
            (iidChannel WY m (subCodebook c k i)).pmf y)| =
        (1 / (K : ℝ)) * |(iidDist P m).pmf x - (G k).pmf x| *
          (((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).pmf i *
            (iidChannel WY m (subCodebook c k i)).pmf y) := by
      intro i y
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ)),
        abs_of_nonneg (mul_nonneg (((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).nonneg i)
          ((iidChannel WY m _).nonneg y))]
    have hinner_i : ∀ i : Fin M,
        ∑ y : Fin m → α,
          |(1 / (K : ℝ)) * ((iidDist P m).pmf x - (G k).pmf x) *
            (((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).pmf i *
              (iidChannel WY m (subCodebook c k i)).pmf y)| =
        (1 / (K : ℝ)) * |(iidDist P m).pmf x - (G k).pmf x| *
          ((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).pmf i := fun i => by
      have h1 : ∀ y,
          |(1 / (K : ℝ)) * ((iidDist P m).pmf x - (G k).pmf x) *
            (((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).pmf i *
              (iidChannel WY m (subCodebook c k i)).pmf y)| =
          (1 / (K : ℝ)) * |(iidDist P m).pmf x - (G k).pmf x| *
            ((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).pmf i *
            (iidChannel WY m (subCodebook c k i)).pmf y := fun y => by
        rw [habs i y]; ring
      refine (Finset.sum_congr rfl fun y _ => h1 y).trans ?_
      rw [← Finset.mul_sum, (iidChannel WY m _).sum_one, mul_one]
    refine (Finset.sum_congr rfl fun i _ => hinner_i i).trans ?_
    let a : ℝ := (1 / (K : ℝ)) * |(iidDist P m).pmf x - (G k).pmf x|
    let g : Fin M → ℝ := fun i => ((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).pmf i
    change ∑ i : Fin M, a * g i = a
    rw [← Finset.mul_sum]
    have hsum_enc : ∑ i : Fin M, g i = 1 := ((likelihoodDmsCode WX WY m hR hRc c).enc (x, k)).sum_one
    rw [hsum_enc, mul_one]
  change (1 / 2) * (∑ t : (Fin m → α) × (Fin M × Fin K) × (Fin m → α),
      |((likelihoodDmsCode WX WY m hR hRc c).jointLaw P hRc).pmf t -
        (idealJoint WX WY m hR hRc c).pmf t|) = _
  rw [hsum_eq]; simp_rw [← Finset.mul_sum]; ring

lemma likelihoodDmsCode_outputDist_absCont {α U' : Type*} [Fintype α] [Fintype U']
    (P : ProbDist α) (WX WY : Channel U' α) (m : ℕ) {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    (c : Fin (floorPow2 m R * floorPow2 m Rc) → (Fin m → U'))
    (hWY : ∀ u, AbsCont (WY u) P) :
    AbsCont ((likelihoodDmsCode WX WY m hR hRc c).outputDist P hRc) (iidDist P m) := by
  intro y hPy
  change ∏ i : Fin m, P.pmf (y i) = 0 at hPy
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hPy
  unfold DmsCode.outputDist DmsCode.jointLaw ProbDist.map; dsimp only
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hy : t.2.2 = y
  · rw [ite_eq_left hy, hy]
    have hdec0 : ((likelihoodDmsCode WX WY m hR hRc c).dec t.2.1).pmf y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (hWY (subCodebook c t.2.1.2 t.2.1.1 i) (y i) hi)
    rw [hdec0, mul_zero]
  · exact ite_eq_right hy

lemma tvDistance_likelihoodCode_outputDist_le {α U' : Type*} [Fintype α] [Fintype U']
    (P : ProbDist α) (WX WY : Channel U' α) (m : ℕ) {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    (c : Fin (floorPow2 m R * floorPow2 m Rc) → (Fin m → U')) :
    tvDistance ((likelihoodDmsCode WX WY m hR hRc c).outputDist P hRc)
      (codebookMixture (Nat.mul_pos (floorPow2_pos m hR) (floorPow2_pos m hRc)) (iidChannel WY m) c) ≤
      tvDistance ((likelihoodDmsCode WX WY m hR hRc c).jointLaw P hRc)
        (idealJoint WX WY m hR hRc c) := by
  rw [← idealJoint_outputDist WX WY m hR hRc c]
  unfold tvDistance DmsCode.outputDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let Q1 : ProbDist ((Fin m → α) × (Fin (floorPow2 m R) × Fin (floorPow2 m Rc)) × (Fin m → α)) :=
    (likelihoodDmsCode WX WY m hR hRc c).jointLaw P hRc
  let Q2 : ProbDist ((Fin m → α) × (Fin (floorPow2 m R) × Fin (floorPow2 m Rc)) × (Fin m → α)) :=
    idealJoint WX WY m hR hRc c
  calc ∑ y : Fin m → α, |(Q1.map (fun t => t.2.2)).pmf y - (Q2.map (fun t => t.2.2)).pmf y|
      = ∑ y : Fin m → α, |∑ t, if t.2.2 = y then (Q1.pmf t - Q2.pmf t) else 0| :=
        Finset.sum_congr rfl fun y _ => by
          congr 1; rw [probDist_map_pmf_t2, probDist_map_pmf_t2, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ => by by_cases h : t.2.2 = y <;> simp [h]
    _ ≤ ∑ y : Fin m → α, ∑ t, |if t.2.2 = y then (Q1.pmf t - Q2.pmf t) else 0| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t, ∑ y : Fin m → α, if t.2.2 = y then |Q1.pmf t - Q2.pmf t| else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => by
          by_cases h : t.2.2 = y <;> simp [h]
    _ = ∑ t, |Q1.pmf t - Q2.pmf t| := Finset.sum_congr rfl fun t _ => by
        rw [Finset.sum_eq_single t.2.2]
        · simp
        · intro y _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Distortion transfer across two joint distributions in terms of their total variation distance. -/
lemma abs_expectDist_sub_le_tv {β : Type*} [Fintype β]
    (P Q : ProbDist β) (f : β → ℝ) {B : ℝ} (hB : ∀ b, |f b| ≤ B) :
    |expectDist P f - expectDist Q f| ≤ 2 * B * tvDistance P Q := by
  unfold expectDist tvDistance
  rw [← Finset.sum_sub_distrib]
  have h1 : |∑ b : β, (P.pmf b * f b - Q.pmf b * f b)| ≤
      ∑ b : β, |P.pmf b - Q.pmf b| * B := by
    calc |∑ b : β, (P.pmf b * f b - Q.pmf b * f b)|
        ≤ ∑ b : β, |P.pmf b * f b - Q.pmf b * f b| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : β, |P.pmf b - Q.pmf b| * |f b| :=
          Finset.sum_congr rfl fun b _ => by rw [← sub_mul, abs_mul]
      _ ≤ ∑ b : β, |P.pmf b - Q.pmf b| * B :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hB b) (abs_nonneg _)
  rw [← Finset.sum_mul] at h1
  linarith

/-- Positive lower bound `p_min > 0` on the nonzero entries of a finite probability distribution `P`. -/
lemma exists_pmf_pos_min {α : Type*} [Fintype α] (P : ProbDist α) :
    ∃ pmin : ℝ, 0 < pmin ∧ pmin ≤ 1 ∧ ∀ a : α, 0 < P.pmf a → pmin ≤ P.pmf a := by
  let S := Finset.univ.filter (fun a : α => 0 < P.pmf a)
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ a : α, P.pmf a = 0 := Finset.sum_eq_zero fun a _ => by
      have hna : a ∉ S := by rw [h]; exact Finset.notMem_empty a
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hna
      exact le_antisymm hna (P.nonneg a)
    linarith [P.sum_one]
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := Finset.exists_min_image S P.pmf hS
  have ha₀_pos : 0 < P.pmf a₀ := (Finset.mem_filter.mp ha₀_mem).2
  have ha₀_le1 : P.pmf a₀ ≤ 1 := by
    calc P.pmf a₀ ≤ ∑ a : α, P.pmf a :=
          Finset.single_le_sum (fun a _ => P.nonneg a) (Finset.mem_univ a₀)
      _ = 1 := P.sum_one
  refine ⟨P.pmf a₀, ha₀_pos, ha₀_le1, fun a ha => ha₀_min a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)⟩

/-- KL divergence continuity transfer against `P^{⊗m}` via entropy continuity + cross-entropy bound. -/
lemma abs_klDivergence_iid_sub_le_tv {α : Type*} [Fintype α]
    (P : ProbDist α) (m : ℕ) (A B : ProbDist (Fin m → α))
    (hA : AbsCont A (iidDist P m)) (hB : AbsCont B (iidDist P m))
    {pmin : ℝ} (hpmin_pos : 0 < pmin) (hpmin_le1 : pmin ≤ 1)
    (hpmin : ∀ a : α, 0 < P.pmf a → pmin ≤ P.pmf a) :
    |klDivergence A (iidDist P m) - klDivergence B (iidDist P m)| ≤
      (m : ℝ) * tvDistance A B * (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin)) +
        binaryEntropy (tvDistance A B) := by
  have hkl_decomp : ∀ Q : ProbDist (Fin m → α), AbsCont Q (iidDist P m) →
      klDivergence Q (iidDist P m) =
        -shannonEntropy Q + ∑ y : Fin m → α, Q.pmf y * (if (iidDist P m).pmf y = 0 then 0 else -log2 ((iidDist P m).pmf y)) := by
    intro Q hQ
    unfold klDivergence shannonEntropy negPLogP
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hqy : Q.pmf y ≤ 0
    · have hqy0 : Q.pmf y = 0 := le_antisymm hqy (Q.nonneg y)
      simp [hqy, hqy0]
    · have hqy_pos : 0 < Q.pmf y := lt_of_not_ge hqy
      have hpy_ne : (iidDist P m).pmf y ≠ 0 := fun h0 => hqy_pos.ne' (hQ y h0)
      have hpy_pos : 0 < (iidDist P m).pmf y := lt_of_le_of_ne ((iidDist P m).nonneg y) (Ne.symm hpy_ne)
      rw [ite_eq_right hqy, ite_eq_right hqy, ite_eq_right hpy_ne,
        log2_div_t2 hqy_pos.ne' hpy_pos.ne']
      ring
  rw [hkl_decomp A hA, hkl_decomp B hB]
  set g : (Fin m → α) → ℝ := fun y =>
    if (iidDist P m).pmf y = 0 then 0 else -log2 ((iidDist P m).pmf y)
  have hg_bound : ∀ y, |g y| ≤ (m : ℝ) * (-log2 pmin) := by
    intro y
    change |if (iidDist P m).pmf y = 0 then 0 else -log2 ((iidDist P m).pmf y)| ≤ _
    split_ifs with h0
    · rw [abs_zero]
      have hlog_le : log2 pmin ≤ 0 := by
        unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpmin_pos.le hpmin_le1) (Real.log_pos (by norm_num)).le
      exact mul_nonneg (Nat.cast_nonneg m) (by linarith)
    · have hpy_pos : 0 < (iidDist P m).pmf y := lt_of_le_of_ne ((iidDist P m).nonneg y) (Ne.symm h0)
      have hpy_le1 : (iidDist P m).pmf y ≤ 1 := by
        calc (iidDist P m).pmf y ≤ ∑ z, (iidDist P m).pmf z :=
              Finset.single_le_sum (fun z _ => (iidDist P m).nonneg z) (Finset.mem_univ y)
          _ = 1 := (iidDist P m).sum_one
      have hpy_ge : pmin ^ m ≤ (iidDist P m).pmf y := by
        change pmin ^ m ≤ ∏ i : Fin m, P.pmf (y i)
        calc pmin ^ m = ∏ _i : Fin m, pmin := by simp
          _ ≤ ∏ i : Fin m, P.pmf (y i) := Finset.prod_le_prod₀ (fun _ _ => hpmin_pos.le) (fun i _ => by
              have hpi_ne : P.pmf (y i) ≠ 0 := fun hpi0 =>
                h0 (Finset.prod_eq_zero (Finset.mem_univ i) hpi0)
              exact hpmin (y i) (lt_of_le_of_ne (P.nonneg (y i)) (Ne.symm hpi_ne)))
      have hneg_nn : 0 ≤ -log2 ((iidDist P m).pmf y) := by
        have : log2 ((iidDist P m).pmf y) ≤ 0 := by
          unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpy_pos.le hpy_le1) (Real.log_pos (by norm_num)).le
        linarith
      rw [abs_of_nonneg hneg_nn]
      have hlog_ge : log2 (pmin ^ m) ≤ log2 ((iidDist P m).pmf y) := by
        unfold log2; exact div_le_div_of_nonneg_right
          (Real.log_le_log (pow_pos hpmin_pos m) hpy_ge) (Real.log_pos (by norm_num)).le
      have hlog_pow : log2 (pmin ^ m) = (m : ℝ) * log2 pmin := by
        unfold log2; rw [Real.log_pow, mul_div_assoc]
      linarith
  have hcross : |∑ y, A.pmf y * g y - ∑ y, B.pmf y * g y| ≤
      2 * ((m : ℝ) * (-log2 pmin)) * tvDistance A B :=
    abs_expectDist_sub_le_tv A B g hg_bound
  have hent : |shannonEntropy A - shannonEntropy B| ≤
      (m : ℝ) * tvDistance A B * log2 (Fintype.card α : ℝ) + binaryEntropy (tvDistance A B) := by
    by_cases hcard : 2 ≤ Fintype.card (Fin m → α)
    · have h1 := abs_shannonEntropy_sub_le_tv A B hcard
      have hcard_eq : (Fintype.card (Fin m → α) : ℝ) = (Fintype.card α : ℝ) ^ m := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [hcard_eq] at h1
      have hlog : log2 ((Fintype.card α : ℝ) ^ m) = (m : ℝ) * log2 (Fintype.card α : ℝ) := by
        unfold log2; rw [Real.log_pow, mul_div_assoc]
      rw [hlog] at h1; linarith
    · have hsub : Subsingleton (Fin m → α) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hAB : A = B := by
        apply probDist_ext_t2; intro y
        have hA1 : A.pmf y = 1 := by
          have := A.sum_one
          rw [Fintype.sum_subsingleton _ y] at this; exact this
        have hB1 : B.pmf y = 1 := by
          have := B.sum_one
          rw [Fintype.sum_subsingleton _ y] at this; exact this
        rw [hA1, hB1]
      rw [hAB, sub_self, abs_zero, tvDistance_self, mul_zero, zero_mul, zero_add]
      exact InfoTheory.Known.binaryEntropy_nonneg (by norm_num) (by norm_num)
  have htri : |-shannonEntropy A + ∑ y, A.pmf y * g y - (-shannonEntropy B + ∑ y, B.pmf y * g y)| ≤
      |shannonEntropy A - shannonEntropy B| + |∑ y, A.pmf y * g y - ∑ y, B.pmf y * g y| := by
    calc |-shannonEntropy A + ∑ y, A.pmf y * g y - (-shannonEntropy B + ∑ y, B.pmf y * g y)|
        = |-(shannonEntropy A - shannonEntropy B) + (∑ y, A.pmf y * g y - ∑ y, B.pmf y * g y)| := by ring_nf
      _ ≤ |-(shannonEntropy A - shannonEntropy B)| + |∑ y, A.pmf y * g y - ∑ y, B.pmf y * g y| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  linarith

/-! ### 4. Random Codebook Expectations & Markov Selection -/

/-- For a random codebook `C ~ (iidDist Q m)^{⊗(M*K)}`, the expected TV distance between
`likelihoodDmsCode` and `idealJoint` is bounded via Pinsker + Jensen by
`√((ln 2 / 2) * E_{C₀}[KL(codebookMixture WX C₀ ‖ P^{⊗m})])`. -/
lemma expect_tv_likelihoodCode_le {α U' : Type*} [Fintype α] [Fintype U']
    (Q : ProbDist U') (WX WY : Channel U' α) (m : ℕ) {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    let P := outputMarginal Q WX
    let M := floorPow2 m R
    let K := floorPow2 m Rc
    expectDist (iidDist (iidDist Q m) (M * K))
      (fun c => tvDistance ((likelihoodDmsCode WX WY m hR hRc c).jointLaw P hRc)
        (idealJoint WX WY m hR hRc c)) ≤
    Real.sqrt ((Real.log 2 / 2) *
      expectDist (iidDist (iidDist Q m) M)
        (fun c₀ => klDivergence (codebookMixture (floorPow2_pos m hR) (iidChannel WX m) c₀)
          (iidDist P m))) := by
  intro P M K
  have hM := floorPow2_pos m hR
  have hK := floorPow2_pos m hRc
  simp_rw [tvDistance_likelihoodCode_idealJoint P WX WY m hR hRc]
  unfold expectDist
  simp_rw [← mul_assoc]
  have h1 : ∑ c : Fin (M * K) → (Fin m → U'),
      (iidDist (iidDist Q m) (M * K)).pmf c * (1 / (K : ℝ)) *
        ∑ k : Fin K, tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) (subCodebook c k)) =
      (1 / (K : ℝ)) * ∑ k : Fin K, ∑ c : Fin (M * K) → (Fin m → U'),
        (iidDist (iidDist Q m) (M * K)).pmf c *
          tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) (subCodebook c k)) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  have hmarg : ∀ k : Fin K,
      (iidDist (iidDist Q m) (M * K)).map (fun c => subCodebook c k) = iidDist (iidDist Q m) M := by
    intro k; apply probDist_ext_t2; intro c₀
    -- Direct product computation via `finProdFinEquiv`
    let e2 : (Fin M × Fin K → (Fin m → U')) ≃ (Fin K → (Fin M → (Fin m → U'))) :=
      { toFun := fun f k' i => f (i, k')
        invFun := fun g p => g p.2 p.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hbij : (iidDist (iidDist Q m) (M * K)).map (fun c => fun p : Fin M × Fin K => c (finProdFinEquiv p)) =
        { pmf := fun f => ∏ k' : Fin K, (iidDist (iidDist Q m) M).pmf (fun i => f (i, k'))
          nonneg := fun f => Finset.prod_nonneg fun k' _ => (iidDist (iidDist Q m) M).nonneg _
          sum_one := by
            have h := (iidDist (iidDist (iidDist Q m) M) K).sum_one
            have heq : ∑ f : Fin M × Fin K → (Fin m → U'),
                ∏ k' : Fin K, (iidDist (iidDist Q m) M).pmf (fun i => f (i, k')) =
                ∑ g : Fin K → (Fin M → (Fin m → U')), (iidDist (iidDist (iidDist Q m) M) K).pmf g :=
              Fintype.sum_equiv e2 _ _ (fun _ => rfl)
            exact heq.trans h } := by
      apply probDist_ext_t2; intro f
      unfold ProbDist.map; dsimp only
      let c_of : Fin (M * K) → (Fin m → U') := fun j => f (finProdFinEquiv.symm j)
      rw [Finset.sum_eq_single c_of]
      · have hcond : (fun p : Fin M × Fin K => c_of (finProdFinEquiv p)) = f := by
          funext p; dsimp only [c_of]; rw [Equiv.symm_apply_apply]
        rw [ite_eq_left hcond]
        change ∏ j : Fin (M * K), (iidDist Q m).pmf (f (finProdFinEquiv.symm j)) =
          ∏ k' : Fin K, ∏ i : Fin M, (iidDist Q m).pmf (f (i, k'))
        have hpeq : ∏ j : Fin (M * K), (iidDist Q m).pmf (f (finProdFinEquiv.symm j)) =
            ∏ p : Fin M × Fin K, (iidDist Q m).pmf (f p) :=
          Fintype.prod_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
        rw [hpeq, Fintype.prod_prod_type, Finset.prod_comm]
      · intro c _ hne
        have hneq : (fun p : Fin M × Fin K => c (finProdFinEquiv p)) ≠ f := by
          intro heq; apply hne; funext j
          have h0 := congrFun heq (finProdFinEquiv.symm j)
          rw [Equiv.apply_symm_apply] at h0
          exact h0
        exact ite_eq_right hneq
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcomp : (iidDist (iidDist Q m) (M * K)).map (fun c => subCodebook c k) =
        ((iidDist (iidDist Q m) (M * K)).map (fun c => fun p : Fin M × Fin K => c (finProdFinEquiv p))).map
          (fun f => fun i => f (i, k)) := by
      rw [map_comp_eq]; rfl
    rw [hcomp, hbij]
    unfold ProbDist.map; dsimp only
    have hseq : ∑ f : Fin M × Fin K → (Fin m → U'),
        (if (fun i => f (i, k)) = c₀ then ∏ k' : Fin K, (iidDist (iidDist Q m) M).pmf (fun i => f (i, k')) else 0) =
        ∑ g : Fin K → (Fin M → (Fin m → U')),
        (if g k = c₀ then (iidDist (iidDist (iidDist Q m) M) K).pmf g else 0) :=
      Fintype.sum_equiv e2 _ _ (fun f => by by_cases h : (fun i => f (i, k)) = c₀ <;> simp [e2, h, iidDist])
    refine (Finset.sum_congr rfl fun f _ => by by_cases h : (fun i => f (i, k)) = c₀ <;> simp [h]).trans (hseq.trans ?_)
    have hcoord := congrArg (fun d => d.pmf c₀) (iidDist_map_coord_t2 (iidDist (iidDist Q m) M) K k)
    exact (Finset.sum_congr rfl fun g _ => by by_cases h : g k = c₀ <;> simp [h]).trans hcoord
  have hterm : ∀ k : Fin K,
      ∑ c : Fin (M * K) → (Fin m → U'),
        (iidDist (iidDist Q m) (M * K)).pmf c *
          tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) (subCodebook c k)) =
      expectDist (iidDist (iidDist Q m) M)
        (fun c₀ => tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀)) := by
    intro k
    have := expectDist_map_t2 (iidDist (iidDist Q m) (M * K)) (fun c => subCodebook c k)
      (fun c₀ => tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀))
    rw [hmarg k] at this; exact this.symm
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hcancel : (1 / (K : ℝ)) * ((K : ℝ) * expectDist (iidDist (iidDist Q m) M)
      (fun c₀ => tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀))) =
      expectDist (iidDist (iidDist Q m) M)
        (fun c₀ => tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀)) := by
    field_simp [hK_ne]
  rw [hcancel]
  -- Now apply Cauchy–Schwarz `(E[TV])^2 ≤ E[TV^2]` and Pinsker `TV^2 ≤ (ln 2 / 2) KL`
  let μ := iidDist (iidDist Q m) M
  have hcs : (expectDist μ (fun c₀ => tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀))) ^ 2 ≤
      expectDist μ (fun c₀ => (tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀)) ^ 2) := by
    unfold expectDist
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun c₀ => Real.sqrt (μ.pmf c₀))
      (fun c₀ => Real.sqrt (μ.pmf c₀) * tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀))
    have hL : ∑ c₀, Real.sqrt (μ.pmf c₀) *
        (Real.sqrt (μ.pmf c₀) * tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀)) =
        ∑ c₀, μ.pmf c₀ * tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀) :=
      Finset.sum_congr rfl fun c₀ _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (μ.nonneg c₀)]
    have hR1 : ∑ c₀, (Real.sqrt (μ.pmf c₀)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (μ.nonneg _)]; exact μ.sum_one
    have hR2 : ∑ c₀, (Real.sqrt (μ.pmf c₀) *
        tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀)) ^ 2 =
        ∑ c₀, μ.pmf c₀ * (tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀)) ^ 2 :=
      Finset.sum_congr rfl fun c₀ _ => by
        rw [mul_pow, Real.sq_sqrt (μ.nonneg c₀)]
    rw [hL, hR1, hR2, one_mul] at h; exact h
  have hpinsk : expectDist μ (fun c₀ => (tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀)) ^ 2) ≤
      (Real.log 2 / 2) * expectDist μ
        (fun c₀ => klDivergence (codebookMixture hM (iidChannel WX m) c₀) (iidDist P m)) := by
    unfold expectDist; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c₀ _ => ?_
    by_cases hμ0 : μ.pmf c₀ = 0
    · simp [hμ0]
    · have hμ_pos : 0 < μ.pmf c₀ := lt_of_le_of_ne (μ.nonneg c₀) (Ne.symm hμ0)
      have hac_c₀ : AbsCont (codebookMixture hM (iidChannel WX m) c₀) (iidDist P m) := by
        intro x hPx
        change ∏ i : Fin m, P.pmf (x i) = 0 at hPx
        obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hPx
        change (1 / (M : ℝ)) * ∑ j : Fin M, (iidChannel WX m (c₀ j)).pmf x = 0
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun j _ => ?_
        have hQji_pos : 0 < Q.pmf (c₀ j i) := by
          have h1 : 0 < (iidDist Q m).pmf (c₀ j) := by
            by_contra hle; have h0 : (iidDist Q m).pmf (c₀ j) = 0 := le_antisymm (not_lt.mp hle) ((iidDist Q m).nonneg _)
            exact hμ0 (Finset.prod_eq_zero (Finset.mem_univ j) h0)
          by_contra hle; have h0 : Q.pmf (c₀ j i) = 0 := le_antisymm (not_lt.mp hle) (Q.nonneg _)
          exact h1.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        have hW0 : (WX (c₀ j i)).pmf (x i) = 0 := by
          have hle : Q.pmf (c₀ j i) * (WX (c₀ j i)).pmf (x i) ≤ P.pmf (x i) :=
            Finset.single_le_sum (fun u _ => mul_nonneg (Q.nonneg u) ((WX u).nonneg (x i))) (Finset.mem_univ (c₀ j i))
          have hmul0 : Q.pmf (c₀ j i) * (WX (c₀ j i)).pmf (x i) = 0 :=
            le_antisymm (hle.trans hi.le) (mul_nonneg (Q.nonneg _) ((WX _).nonneg _))
          exact (mul_eq_zero.mp hmul0).resolve_left hQji_pos.ne'
        exact Finset.prod_eq_zero (Finset.mem_univ i) hW0
      have hp := pinsker_inequality (codebookMixture hM (iidChannel WX m) c₀) (iidDist P m) hac_c₀
      rw [tvDistance_comm] at hp
      have hsq : (tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀)) ^ 2 ≤
          (Real.log 2 / 2) * klDivergence (codebookMixture hM (iidChannel WX m) c₀) (iidDist P m) := by linarith
      calc μ.pmf c₀ * (tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀)) ^ 2
          ≤ μ.pmf c₀ * ((Real.log 2 / 2) * klDivergence (codebookMixture hM (iidChannel WX m) c₀) (iidDist P m)) :=
            mul_le_mul_of_nonneg_left hsq (μ.nonneg c₀)
        _ = _ := by ring
  have hnn : 0 ≤ expectDist μ (fun c₀ => tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀)) :=
    Finset.sum_nonneg fun c₀ _ => mul_nonneg (μ.nonneg c₀) (tvDistance_nonneg _ _)
  calc expectDist μ (fun c₀ => tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀))
      = Real.sqrt ((expectDist μ (fun c₀ => tvDistance (iidDist P m) (codebookMixture hM (iidChannel WX m) c₀))) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((Real.log 2 / 2) * expectDist μ
          (fun c₀ => klDivergence (codebookMixture hM (iidChannel WX m) c₀) (iidDist P m))) :=
        Real.sqrt_le_sqrt (hcs.trans hpinsk)

/-- Expected excess distortion `E_C[max (D(Q_C) - E_{J'}[d]) 0] ≤ d_bound / √(n + 1)`
by the second-moment / variance bound on i.i.d. averages. -/
lemma expect_ideal_distortion_excess_le {α U' : Type*} [Fintype α] [Fintype U']
    (Q : ProbDist U') (WX WY : Channel U' α) (d : α → α → ℝ) (n : ℕ)
    {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ a b, |d a b| ≤ B) :
    let m := n + 1
    let M := floorPow2 m R
    let K := floorPow2 m Rc
    let D0 := expectDist Q (fun u => expectDist ((WX u).prod (WY u)) (fun p => d p.1 p.2))
    expectDist (iidDist (iidDist Q m) (M * K))
      (fun c => max ((1 / (m : ℝ)) * expectDist (idealJoint WX WY m hR hRc c)
        (fun t => ∑ i : Fin m, d (t.1 i) (t.2.2 i)) - D0) 0) ≤
    B / Real.sqrt (m : ℝ) := by
  intro m M K D0
  let h : U' → ℝ := fun u => expectDist ((WX u).prod (WY u)) (fun p => d p.1 p.2)
  have hh_bound : ∀ u, |h u| ≤ B := fun u => by
    unfold h expectDist
    calc |∑ p : α × α, ((WX u).prod (WY u)).pmf p * d p.1 p.2|
        ≤ ∑ p : α × α, |((WX u).prod (WY u)).pmf p * d p.1 p.2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : α × α, ((WX u).prod (WY u)).pmf p * |d p.1 p.2| :=
          Finset.sum_congr rfl fun p _ => by rw [abs_mul, abs_of_nonneg (((WX u).prod (WY u)).nonneg p)]
      _ ≤ ∑ p : α × α, ((WX u).prod (WY u)).pmf p * B :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hB p.1 p.2) (((WX u).prod (WY u)).nonneg p)
      _ = B := by rw [← Finset.sum_mul, ((WX u).prod (WY u)).sum_one, one_mul]
  -- Under `idealJoint`, the distortion is `(1 / (M * K)) * ∑ j, (1 / m) * ∑ i, h (c j i)`!
  have hideal : ∀ c : Fin (M * K) → (Fin m → U'),
      (1 / (m : ℝ)) * expectDist (idealJoint WX WY m hR hRc c)
        (fun t => ∑ i : Fin m, d (t.1 i) (t.2.2 i)) =
      (1 / ((M * K : ℕ) : ℝ)) * ∑ j : Fin (M * K), (1 / (m : ℝ)) * ∑ i : Fin m, h (c j i) := by
    intro c
    unfold expectDist
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ x : Fin m → α,
        ∑ ly : (Fin M × Fin K) × (Fin m → α),
          (idealJoint WX WY m hR hRc c).pmf (x, ly) * (∑ i : Fin m, d (x i) (ly.2 i)) =
        ∑ l : Fin M × Fin K, ∑ y : Fin m → α,
          (idealJoint WX WY m hR hRc c).pmf (x, l, y) * (∑ i : Fin m, d (x i) (y i)) := fun x =>
      Fintype.sum_prod_type _
    have hinner : ∀ l : Fin M × Fin K,
        ∑ x : Fin m → α, ∑ y : Fin m → α,
          (idealJoint WX WY m hR hRc c).pmf (x, l, y) * (∑ i : Fin m, d (x i) (y i)) =
        (1 / (M : ℝ)) * (1 / (K : ℝ)) * ∑ i : Fin m, h (subCodebook c l.2 l.1 i) := by
      intro l
      let u := subCodebook c l.2 l.1
      have hfactor : ∀ x y, (idealJoint WX WY m hR hRc c).pmf (x, l, y) =
          (1 / (M : ℝ)) * (1 / (K : ℝ)) *
            ((iidChannel WX m u).prod (iidChannel WY m u)).pmf (x, y) := fun _ _ => by
        change (1 / (M : ℝ)) * (1 / (K : ℝ)) * (iidChannel WX m u).pmf _ * (iidChannel WY m u).pmf _ = _
        change _ = (1 / (M : ℝ)) * (1 / (K : ℝ)) * ((iidChannel WX m u).pmf _ * (iidChannel WY m u).pmf _)
        ring
      simp_rw [hfactor, mul_assoc, ← Finset.mul_sum]
      congr 1; congr 1
      have hsum_i : ∑ x : Fin m → α, ∑ y : Fin m → α,
          ((iidChannel WX m u).prod (iidChannel WY m u)).pmf (x, y) * (∑ i : Fin m, d (x i) (y i)) =
          ∑ i : Fin m, ∑ p : (Fin m → α) × (Fin m → α),
            ((iidChannel WX m u).prod (iidChannel WY m u)).pmf p * d (p.1 i) (p.2 i) := by
        rw [← Fintype.sum_prod_type (f := fun p : (Fin m → α) × (Fin m → α) =>
          ((iidChannel WX m u).prod (iidChannel WY m u)).pmf p * ∑ i : Fin m, d (p.1 i) (p.2 i))]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsum_i]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm := expectDist_map_t2 ((iidChannel WX m u).prod (iidChannel WY m u))
        (fun p => (p.1 i, p.2 i)) (fun q => d q.1 q.2)
      have hmarg : ((iidChannel WX m u).prod (iidChannel WY m u)).map (fun p => (p.1 i, p.2 i)) =
          (WX (u i)).prod (WY (u i)) := by
        apply probDist_ext_t2; rintro ⟨a, b⟩
        unfold ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x : Fin m → α,
            ∑ y : Fin m → α, (if (x i, y i) = (a, b) then (iidChannel WX m u).pmf x * (iidChannel WY m u).pmf y else 0) =
            (if x i = a then (iidChannel WX m u).pmf x else 0) *
              (∑ y : Fin m → α, if y i = b then (iidChannel WY m u).pmf y else 0) := by
          intro x; by_cases hx : x i = a
          · rw [ite_eq_left hx, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by by_cases hy : y i = b <;> simp [hx, hy]
          · rw [ite_eq_right hx, zero_mul]
            exact Finset.sum_eq_zero fun y _ => by simp [hx]
        have h1' : ∑ x : Fin m → α, ∑ y : Fin m → α,
            (if (x i, y i) = (a, b) then ((iidChannel WX m u).prod (iidChannel WY m u)).pmf (x, y) else 0) =
            (∑ x : Fin m → α, if x i = a then (iidChannel WX m u).pmf x else 0) *
              (∑ y : Fin m → α, if y i = b then (iidChannel WY m u).pmf y else 0) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => h1 x
        have hch_marg : ∀ (W : Channel U' α) (a' : α),
            ∑ x : Fin m → α, (if x i = a' then (iidChannel W m u).pmf x else 0) = (W (u i)).pmf a' := by
          intro W a'
          have hprod_sum : ∑ x : Fin m → α, (if x i = a' then ∏ j : Fin m, (W (u j)).pmf (x j) else 0) =
              ∏ j : Fin m, ∑ b' : α, (if j = i then (if b' = a' then (W (u j)).pmf b' else 0) else (W (u j)).pmf b') := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x i = a'
            · rw [ite_eq_left hx]
              refine Finset.prod_congr rfl fun j _ => ?_
              by_cases hji : j = i
              · subst hji; simp [hx]
              · simp [hji]
            · rw [ite_eq_right hx]
              symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx])
          rw [show (∑ x : Fin m → α, if x i = a' then (iidChannel W m u).pmf x else 0) =
            ∑ x : Fin m → α, if x i = a' then ∏ j : Fin m, (W (u j)).pmf (x j) else 0 from rfl]
          rw [hprod_sum, Finset.prod_eq_single i]
          · simp [Finset.sum_ite_eq']
          · intro j _ hne; simp [hne, (W (u j)).sum_one]
          · intro h; exact absurd (Finset.mem_univ _) h
        refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases h : (x i, y i) = (a, b) <;> simp [h]).trans (h1'.trans ?_)
        rw [hch_marg WX a, hch_marg WY b]; rfl
      rw [hmarg] at hm; exact hm.symm
    have hre : ∑ x : Fin m → α, ∑ ly : (Fin M × Fin K) × (Fin m → α),
          (idealJoint WX WY m hR hRc c).pmf (x, ly) * (∑ i : Fin m, d (x i) (ly.2 i)) =
        ∑ l : Fin M × Fin K, ∑ x : Fin m → α, ∑ y : Fin m → α,
          (idealJoint WX WY m hR hRc c).pmf (x, l, y) * (∑ i : Fin m, d (x i) (y i)) := by
      simp_rw [hsplit]; exact Finset.sum_comm
    rw [hre]; simp_rw [hinner]
    rw [← Finset.mul_sum]
    have heq : ∑ l : Fin M × Fin K, ∑ i : Fin m, h (subCodebook c l.2 l.1 i) =
        ∑ j : Fin (M * K), ∑ i : Fin m, h (c j i) :=
      Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)
    rw [heq, Nat.cast_mul]; simp_rw [← Finset.mul_sum]; ring
  -- Bound `max (avg - D0) 0 ≤ (1 / (M*K)) ∑ j, |avg_j - D0|`, then take expectation over `C`
  have hsingle : expectDist (iidDist Q m) (fun u => |(1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0|) ≤
      B / Real.sqrt (m : ℝ) := by
    let μ := iidDist Q m
    have hcs : (expectDist μ (fun u => |(1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0|)) ^ 2 ≤
        expectDist μ (fun u => ((1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0) ^ 2) := by
      unfold expectDist
      have hle := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun u => Real.sqrt (μ.pmf u))
        (fun u => Real.sqrt (μ.pmf u) * |(1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0|)
      have hL : ∑ u, Real.sqrt (μ.pmf u) *
          (Real.sqrt (μ.pmf u) * |(1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0|) =
          ∑ u, μ.pmf u * |(1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0| :=
        Finset.sum_congr rfl fun u _ => by rw [← mul_assoc, Real.mul_self_sqrt (μ.nonneg u)]
      have hR1 : ∑ u, (Real.sqrt (μ.pmf u)) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (μ.nonneg _)]; exact μ.sum_one
      have hR2 : ∑ u, (Real.sqrt (μ.pmf u) * |(1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0|) ^ 2 =
          ∑ u, μ.pmf u * ((1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0) ^ 2 :=
        Finset.sum_congr rfl fun u _ => by rw [mul_pow, Real.sq_sqrt (μ.nonneg u), sq_abs]
      rw [hL, hR1, hR2, one_mul] at hle; exact hle
    -- Compute variance of `(1/m) ∑ (h (u i) - D0)` = `(1/m) E[(h(U) - D0)^2] ≤ B^2 / m`
    have hvar : expectDist μ (fun u => ((1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0) ^ 2) ≤
        B ^ 2 / (m : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hdiff : ∀ u : Fin m → U',
          (1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0 =
          (1 / (m : ℝ)) * ∑ i : Fin m, (h (u i) - D0) := fun u => by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_ne]
      simp_rw [hdiff, mul_pow]
      have hexp : expectDist μ (fun u => (1 / (m : ℝ)) ^ 2 * (∑ i : Fin m, (h (u i) - D0)) ^ 2) =
          (1 / (m : ℝ)) ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
            expectDist μ (fun u => (h (u i) - D0) * (h (u j) - D0)) := by
        unfold expectDist
        calc ∑ u, μ.pmf u * ((1 / (m : ℝ)) ^ 2 * (∑ i : Fin m, (h (u i) - D0)) ^ 2)
            = ∑ u, ∑ i : Fin m, ∑ j : Fin m, (1 / (m : ℝ)) ^ 2 * (μ.pmf u * ((h (u i) - D0) * (h (u j) - D0))) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              have hsq_sum : (∑ i : Fin m, (h (u i) - D0)) ^ 2 =
                  ∑ i : Fin m, ∑ j : Fin m, (h (u i) - D0) * (h (u j) - D0) := by
                rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
              rw [hsq_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i : Fin m, ∑ u, ∑ j : Fin m, (1 / (m : ℝ)) ^ 2 * (μ.pmf u * ((h (u i) - D0) * (h (u j) - D0))) :=
              Finset.sum_comm
          _ = ∑ i : Fin m, ∑ j : Fin m, ∑ u, (1 / (m : ℝ)) ^ 2 * (μ.pmf u * ((h (u i) - D0) * (h (u j) - D0))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = (1 / (m : ℝ)) ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
                ∑ u, μ.pmf u * ((h (u i) - D0) * (h (u j) - D0)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hexp]
      have hzero_mean : expectDist Q (fun u => h u - D0) = 0 := by
        unfold expectDist D0
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_one, one_mul]
        exact sub_self _
      have hcross : ∀ i j : Fin m, i ≠ j →
          expectDist μ (fun u => (h (u i) - D0) * (h (u j) - D0)) = 0 := by
        intro i j hij
        have hpair : μ.map (fun u => (u i, u j)) = Q.prod Q := by
          apply probDist_ext_t2; rintro ⟨a, b⟩
          unfold ProbDist.map; dsimp only
          have hprod : ∑ u : Fin m → U', (if (u i, u j) = (a, b) then ∏ k : Fin m, Q.pmf (u k) else 0) =
              ∏ k : Fin m, ∑ v : U', (if k = i then (if v = a then Q.pmf v else 0)
                else if k = j then (if v = b then Q.pmf v else 0) else Q.pmf v) := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hcond : (u i, u j) = (a, b)
            · rw [ite_eq_left hcond]
              obtain ⟨hi, hj⟩ := Prod.mk.inj hcond
              refine Finset.prod_congr rfl fun k _ => ?_
              by_cases hki : k = i
              · subst hki; simp [hi]
              · by_cases hkj : k = j
                · subst hkj; simp [hki, hj]
                · simp [hki, hkj]
            · rw [ite_eq_right hcond]
              symm
              by_cases hi : u i = a
              · have hj : u j ≠ b := fun h => hcond (Prod.ext hi h)
                exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hij.symm, hj])
              · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
          refine (Finset.sum_congr rfl fun u _ => by
            by_cases hc : (u i, u j) = (a, b) <;> simp [hc, μ, iidDist]).trans (hprod.trans ?_)
          have h1 : ∏ k : Fin m, ∑ v : U', (if k = i then (if v = a then Q.pmf v else 0)
              else if k = j then (if v = b then Q.pmf v else 0) else Q.pmf v) =
              (∑ v : U', if v = a then Q.pmf v else 0) * (∑ v : U', if v = b then Q.pmf v else 0) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [ite_true]
            rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
            simp only [hij.symm, ite_false, ite_true]
            have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
                ∑ v : U', (if k = i then (if v = a then Q.pmf v else 0)
                  else if k = j then (if v = b then Q.pmf v else 0) else Q.pmf v) = 1 :=
              Finset.prod_eq_one fun k hk => by
                have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
                have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [hki, hkj, Q.sum_one]
            rw [hrest, mul_one]
          rw [h1]; simp; rfl
        have hm := expectDist_map_t2 μ (fun u => (u i, u j)) (fun p => (h p.1 - D0) * (h p.2 - D0))
        rw [hpair] at hm
        change expectDist μ ((fun p => (h p.1 - D0) * (h p.2 - D0)) ∘ (fun u => (u i, u j))) = 0
        rw [← hm]
        unfold expectDist; rw [Fintype.sum_prod_type]
        calc ∑ a : U', ∑ b : U', Q.pmf a * Q.pmf b * ((h a - D0) * (h b - D0))
            = (∑ a : U', Q.pmf a * (h a - D0)) * (∑ b : U', Q.pmf b * (h b - D0)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          _ = 0 := by rw [show ∑ a : U', Q.pmf a * (h a - D0) = 0 from hzero_mean, zero_mul]
      have hdiag : ∀ i : Fin m, expectDist μ (fun u => (h (u i) - D0) * (h (u i) - D0)) ≤ B ^ 2 := by
        intro i
        have hm := expectDist_map_t2 μ (fun u => u i) (fun v => (h v - D0) ^ 2)
        rw [iidDist_map_coord_t2 Q m i] at hm
        have hsq_eq : expectDist μ (fun u => (h (u i) - D0) * (h (u i) - D0)) =
            expectDist Q (fun v => (h v - D0) ^ 2) := by
          simp_rw [← sq]; exact hm.symm
        rw [hsq_eq]
        have hvar_le : expectDist Q (fun v => (h v - D0) ^ 2) =
            expectDist Q (fun v => (h v) ^ 2) - D0 ^ 2 := by
          have hD0_eq' : D0 = expectDist Q h := rfl
          rw [hD0_eq']; unfold expectDist
          have h1 : ∀ v, Q.pmf v * (h v - ∑ u, Q.pmf u * h u) ^ 2 =
              Q.pmf v * (h v) ^ 2 - 2 * (∑ u, Q.pmf u * h u) * (Q.pmf v * h v) +
              Q.pmf v * (∑ u, Q.pmf u * h u) ^ 2 := fun _ => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Q.sum_one, one_mul]
          ring
        rw [hvar_le]
        have h2 : expectDist Q (fun v => (h v) ^ 2) ≤ B ^ 2 := by
          unfold expectDist
          calc ∑ v, Q.pmf v * (h v) ^ 2 ≤ ∑ v, Q.pmf v * B ^ 2 :=
                Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
                  (by rw [← sq_abs (h v)]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_bound v) 2) (Q.nonneg v)
            _ = B ^ 2 := by rw [← Finset.sum_mul, Q.sum_one, one_mul]
        nlinarith [sq_nonneg D0]
      have hsum_ij : ∑ i : Fin m, ∑ j : Fin m,
          expectDist μ (fun u => (h (u i) - D0) * (h (u j) - D0)) ≤ (m : ℝ) * B ^ 2 := by
        calc ∑ i : Fin m, ∑ j : Fin m, expectDist μ (fun u => (h (u i) - D0) * (h (u j) - D0))
            = ∑ i : Fin m, expectDist μ (fun u => (h (u i) - D0) * (h (u i) - D0)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single i]
              · intro j _ hne; exact hcross i j hne.symm
              · intro h; exact absurd (Finset.mem_univ _) h
          _ ≤ ∑ _i : Fin m, B ^ 2 := Finset.sum_le_sum fun i _ => hdiag i
          _ = (m : ℝ) * B ^ 2 := by simp
      calc (1 / (m : ℝ)) ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
              expectDist μ (fun u => (h (u i) - D0) * (h (u j) - D0))
          ≤ (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * B ^ 2) := mul_le_mul_of_nonneg_left hsum_ij (by positivity)
        _ = B ^ 2 / (m : ℝ) := by field_simp [hm_ne]
    have hnn : 0 ≤ expectDist μ (fun u => |(1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0|) :=
      Finset.sum_nonneg fun u _ => mul_nonneg (μ.nonneg u) (abs_nonneg _)
    calc expectDist μ (fun u => |(1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0|)
        = Real.sqrt ((expectDist μ (fun u => |(1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0|)) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (B ^ 2 / (m : ℝ)) := Real.sqrt_le_sqrt (hcs.trans hvar)
      _ = B / Real.sqrt (m : ℝ) := by rw [Real.sqrt_div (sq_nonneg B), Real.sqrt_sq hB0]
  -- Average over `j : Fin (M * K)`
  have hMK_pos : 0 < M * K := Nat.mul_pos (floorPow2_pos m hR) (floorPow2_pos m hRc)
  have hMK_ne : ((M * K : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hMK_pos.ne'
  calc expectDist (iidDist (iidDist Q m) (M * K))
        (fun c => max ((1 / (m : ℝ)) * expectDist (idealJoint WX WY m hR hRc c)
          (fun t => ∑ i : Fin m, d (t.1 i) (t.2.2 i)) - D0) 0)
      ≤ expectDist (iidDist (iidDist Q m) (M * K))
          (fun c => (1 / ((M * K : ℕ) : ℝ)) * ∑ j : Fin (M * K),
            |(1 / (m : ℝ)) * (∑ i : Fin m, h (c j i)) - D0|) := by
        unfold expectDist
        refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ ((iidDist _ _).nonneg c)
        change max ((1 / (m : ℝ)) * expectDist (idealJoint WX WY m hR hRc c)
          (fun t => ∑ i : Fin m, d (t.1 i) (t.2.2 i)) - D0) 0 ≤ _
        rw [hideal c]
        have havg : (1 / ((M * K : ℕ) : ℝ)) * (∑ j : Fin (M * K), (1 / (m : ℝ)) * ∑ i : Fin m, h (c j i)) - D0 =
            (1 / ((M * K : ℕ) : ℝ)) * ∑ j : Fin (M * K), ((1 / (m : ℝ)) * (∑ i : Fin m, h (c j i)) - D0) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hMK_ne]
        rw [havg]
        refine max_le ?_ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => le_abs_self _) (by positivity)
    _ = (1 / ((M * K : ℕ) : ℝ)) * ∑ j : Fin (M * K),
          expectDist (iidDist Q m) (fun u => |(1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0|) := by
        unfold expectDist
        have hswap : ∑ c : Fin (M * K) → (Fin m → U'),
            (iidDist (iidDist Q m) (M * K)).pmf c *
              ((1 / ((M * K : ℕ) : ℝ)) * ∑ j : Fin (M * K), |(1 / (m : ℝ)) * (∑ i : Fin m, h (c j i)) - D0|) =
            (1 / ((M * K : ℕ) : ℝ)) * ∑ j : Fin (M * K), ∑ c : Fin (M * K) → (Fin m → U'),
              (iidDist (iidDist Q m) (M * K)).pmf c * |(1 / (m : ℝ)) * (∑ i : Fin m, h (c j i)) - D0| := by
          rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hswap]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hm := expectDist_map_t2 (iidDist (iidDist Q m) (M * K)) (fun c => c j)
          (fun u => |(1 / (m : ℝ)) * (∑ i : Fin m, h (u i)) - D0|)
        rw [iidDist_map_coord_t2] at hm; exact hm.symm
    _ ≤ (1 / ((M * K : ℕ) : ℝ)) * ∑ _j : Fin (M * K), (B / Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hsingle) (by positivity)
    _ = B / Real.sqrt (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hMK_ne]

/-- **Deterministic codebook selection via Markov's inequality** on three nonnegative functions
`f₁, f₂, f₃ : β → ℝ`: if `t₁, t₂ > 0` with `E[f₁]/t₁ + E[f₂]/t₂ < 1`, then there exists `b` in
the support of `μ` with `f₁ b ≤ t₁`, `f₂ b ≤ t₂`, and
`f₃ b ≤ (1 - E[f₁]/t₁ - E[f₂]/t₂)⁻¹ * E[f₃]`. -/
lemma exists_good_of_three_nonneg {β : Type*} [Fintype β] (μ : ProbDist β)
    (f₁ f₂ f₃ : β → ℝ) (hf₁ : ∀ b, 0 ≤ f₁ b) (hf₂ : ∀ b, 0 ≤ f₂ b) (hf₃ : ∀ b, 0 ≤ f₃ b)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hfrac : expectDist μ f₁ / t₁ + expectDist μ f₂ / t₂ < 1) :
    ∃ b : β, 0 < μ.pmf b ∧ f₁ b ≤ t₁ ∧ f₂ b ≤ t₂ ∧
      f₃ b ≤ (1 - expectDist μ f₁ / t₁ - expectDist μ f₂ / t₂)⁻¹ * expectDist μ f₃ := by
  let E : Finset β := Finset.univ.filter (fun b => f₁ b ≤ t₁ ∧ f₂ b ≤ t₂)
  have hEc_le : ∑ b ∈ Finset.univ \ E, μ.pmf b ≤ expectDist μ f₁ / t₁ + expectDist μ f₂ / t₂ := by
    have h1 : ∀ b ∈ Finset.univ \ E, μ.pmf b ≤ μ.pmf b * (f₁ b / t₁ + f₂ b / t₂) := by
      intro b hb
      have hnot : ¬ (f₁ b ≤ t₁ ∧ f₂ b ≤ t₂) := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, E, Finset.mem_filter] at hb
        exact hb
      have hge1 : 1 ≤ f₁ b / t₁ + f₂ b / t₂ := by
        rcases not_and_or.mp hnot with h | h
        · have : 1 ≤ f₁ b / t₁ := (one_le_div ht₁).mpr (le_of_not_ge h)
          linarith [div_nonneg (hf₂ b) ht₂.le]
        · have : 1 ≤ f₂ b / t₂ := (one_le_div ht₂).mpr (le_of_not_ge h)
          linarith [div_nonneg (hf₁ b) ht₁.le]
      calc μ.pmf b = μ.pmf b * 1 := (mul_one _).symm
        _ ≤ μ.pmf b * (f₁ b / t₁ + f₂ b / t₂) := mul_le_mul_of_nonneg_left hge1 (μ.nonneg b)
    calc ∑ b ∈ Finset.univ \ E, μ.pmf b
        ≤ ∑ b ∈ Finset.univ \ E, μ.pmf b * (f₁ b / t₁ + f₂ b / t₂) := Finset.sum_le_sum h1
      _ ≤ ∑ b : β, μ.pmf b * (f₁ b / t₁ + f₂ b / t₂) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
            (fun b _ _ => mul_nonneg (μ.nonneg b) (add_nonneg (div_nonneg (hf₁ b) ht₁.le) (div_nonneg (hf₂ b) ht₂.le)))
      _ = expectDist μ f₁ / t₁ + expectDist μ f₂ / t₂ := by
          unfold expectDist
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
  have hE_ge : 1 - expectDist μ f₁ / t₁ - expectDist μ f₂ / t₂ ≤ ∑ b ∈ E, μ.pmf b := by
    have hsum : ∑ b ∈ E, μ.pmf b + ∑ b ∈ Finset.univ \ E, μ.pmf b = 1 := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ E), μ.sum_one]
    linarith
  have hE_pos : 0 < ∑ b ∈ E, μ.pmf b := by linarith
  by_contra hall
  push_neg at hall
  have hgt : expectDist μ f₃ < ∑ b ∈ E, μ.pmf b * f₃ b := by
    let thresh := (1 - expectDist μ f₁ / t₁ - expectDist μ f₂ / t₂)⁻¹ * expectDist μ f₃
    have hpos_den : 0 < 1 - expectDist μ f₁ / t₁ - expectDist μ f₂ / t₂ := by linarith
    have hE_nonempty : ∃ b ∈ E, 0 < μ.pmf b := by
      by_contra h0; push_neg at h0
      have : ∑ b ∈ E, μ.pmf b = 0 := Finset.sum_eq_zero fun b hb => le_antisymm (h0 b hb) (μ.nonneg b)
      linarith
    have hstrict : (∑ b ∈ E, μ.pmf b) * thresh < ∑ b ∈ E, μ.pmf b * f₃ b := by
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum (fun b hb => ?_) ?_
      · by_cases hpb : μ.pmf b = 0
        · simp [hpb]
        · have hpb_pos : 0 < μ.pmf b := lt_of_le_of_ne (μ.nonneg b) (Ne.symm hpb)
          have hmem := (Finset.mem_filter.mp hb).2
          exact mul_le_mul_of_nonneg_left (hall b hpb_pos hmem.1 hmem.2).le hpb_pos.le
      · obtain ⟨b₀, hb₀, hpb₀⟩ := hE_nonempty
        have hmem := (Finset.mem_filter.mp hb₀).2
        exact ⟨b₀, hb₀, mul_lt_mul_of_pos_left (hall b₀ hpb₀ hmem.1 hmem.2) hpb₀⟩
    have hge_exp : expectDist μ f₃ ≤ (∑ b ∈ E, μ.pmf b) * thresh := by
      have hEf3_nn : 0 ≤ expectDist μ f₃ := Finset.sum_nonneg fun b _ => mul_nonneg (μ.nonneg b) (hf₃ b)
      calc expectDist μ f₃
          = (1 - expectDist μ f₁ / t₁ - expectDist μ f₂ / t₂) * thresh := by
            dsimp only [thresh]; rw [mul_inv_cancel_left₀ (ne_of_gt hpos_den)]
        _ ≤ (∑ b ∈ E, μ.pmf b) * thresh :=
            mul_le_mul_of_nonneg_right hE_ge (mul_nonneg (inv_nonneg.mpr hpos_den.le) hEf3_nn)
    linarith
  have hle_exp : ∑ b ∈ E, μ.pmf b * f₃ b ≤ expectDist μ f₃ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun b _ _ => mul_nonneg (μ.nonneg b) (hf₃ b))
  linarith

/-! ### 5. Unified Random-Codebook Achievability (Theorem 2 & Proposition 2(b)) -/

/-- Support-aware version of `expect_kl_idealOutput_decomp`: every codeword `c` with positive
probability under `iidDist (iidDist Q m) N` induces a mixture `F_c ≪ P_Y^{⊗m} ≪ P^{⊗m}`. -/
lemma expect_kl_idealOutput_decomp' {α U' : Type*} [Fintype α] [Fintype U']
    (P : ProbDist α) (Q : ProbDist U') (WY : Channel U' α) (m N : ℕ) (hN : 0 < N)
    (hac : AbsCont (outputMarginal Q WY) P) :
    expectDist (iidDist (iidDist Q m) N)
      (fun c => klDivergence (codebookMixture hN (iidChannel WY m) c) (iidDist P m)) =
    (m : ℝ) * klDivergence (outputMarginal Q WY) P +
    expectDist (iidDist (iidDist Q m) N)
      (fun c => klDivergence (codebookMixture hN (iidChannel WY m) c) (iidDist (outputMarginal Q WY) m)) := by
  let PY := outputMarginal Q WY
  let μ := iidDist (iidDist Q m) N
  have hF_ac_PY : ∀ c : Fin N → (Fin m → U'), 0 < μ.pmf c →
      AbsCont (codebookMixture hN (iidChannel WY m) c) (iidDist PY m) := by
    intro c hc y hPYy
    change ∏ i : Fin m, PY.pmf (y i) = 0 at hPYy
    change (1 / (N : ℝ)) * ∑ j : Fin N, (iidChannel WY m (c j)).pmf y = 0
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hPYy
    -- Since `μ.pmf c > 0`, `Q.pmf (c j i) > 0`, so `(WY (c j i)).pmf (y i) = 0` from `PY.pmf (y i) = 0`.
    have hQji_pos : 0 < Q.pmf (c j i) := by
      have h1 : ∀ j' : Fin N, 0 < (iidDist Q m).pmf (c j') := fun j' => by
        by_contra h0
        have heq : (iidDist Q m).pmf (c j') = 0 := le_antisymm (not_lt.mp h0) ((iidDist Q m).nonneg _)
        have : μ.pmf c = 0 := Finset.prod_eq_zero (Finset.mem_univ j') heq
        linarith
      have h2 := h1 j
      by_contra h0
      have heq : Q.pmf (c j i) = 0 := le_antisymm (not_lt.mp h0) (Q.nonneg _)
      have : (iidDist Q m).pmf (c j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) heq
      linarith
    have hW0 : (WY (c j i)).pmf (y i) = 0 := by
      have hle : Q.pmf (c j i) * (WY (c j i)).pmf (y i) ≤ PY.pmf (y i) :=
        Finset.single_le_sum (fun u _ => mul_nonneg (Q.nonneg u) ((WY u).nonneg (y i)))
          (Finset.mem_univ (c j i))
      have hmul0 : Q.pmf (c j i) * (WY (c j i)).pmf (y i) = 0 :=
        le_antisymm (hle.trans hi.le) (mul_nonneg (Q.nonneg _) ((WY _).nonneg _))
      exact (mul_eq_zero.mp hmul0).resolve_left hQji_pos.ne'
    exact Finset.prod_eq_zero (Finset.mem_univ i) hW0
  have hPY_ac_P : AbsCont (iidDist PY m) (iidDist P m) := by
    intro y hPy
    change ∏ i : Fin m, P.pmf (y i) = 0 at hPy
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hPy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hac (y i) hi)
  let g : (Fin m → α) → ℝ := fun y =>
    if (iidDist PY m).pmf y ≤ 0 then 0 else log2 ((iidDist PY m).pmf y / (iidDist P m).pmf y)
  have hpoint : ∀ c : Fin N → (Fin m → U'), 0 < μ.pmf c →
      klDivergence (codebookMixture hN (iidChannel WY m) c) (iidDist P m) =
      klDivergence (codebookMixture hN (iidChannel WY m) c) (iidDist PY m) +
      ∑ y : Fin m → α, (codebookMixture hN (iidChannel WY m) c).pmf y * g y := by
    intro c hc
    unfold klDivergence; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    set F := codebookMixture hN (iidChannel WY m) c
    by_cases hFy : F.pmf y ≤ 0
    · have hFy0 : F.pmf y = 0 := le_antisymm hFy (F.nonneg y)
      simp [hFy, hFy0]
    · have hFy_pos : 0 < F.pmf y := lt_of_not_ge hFy
      have hPY_nle : ¬ (iidDist PY m).pmf y ≤ 0 := fun hle =>
        hFy_pos.ne' (hF_ac_PY c hc y (le_antisymm hle ((iidDist PY m).nonneg y)))
      have hPY_pos : 0 < (iidDist PY m).pmf y := lt_of_not_ge hPY_nle
      have hP_ne : (iidDist P m).pmf y ≠ 0 := fun h0 => hPY_pos.ne' (hPY_ac_P y h0)
      have hP_pos : 0 < (iidDist P m).pmf y := lt_of_le_of_ne ((iidDist P m).nonneg y) (Ne.symm hP_ne)
      rw [ite_eq_right hFy, ite_eq_right hFy]
      dsimp only [g]; rw [ite_eq_right hPY_nle]
      rw [log2_div_t2 hFy_pos.ne' hP_pos.ne', log2_div_t2 hFy_pos.ne' hPY_pos.ne',
        log2_div_t2 hPY_pos.ne' hP_pos.ne']
      ring
  have hmean : ∀ y : Fin m → α,
      expectDist μ (fun c => (codebookMixture hN (iidChannel WY m) c).pmf y) = (iidDist PY m).pmf y := by
    intro y
    unfold expectDist
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : ∑ c, μ.pmf c * (codebookMixture hN (iidChannel WY m) c).pmf y =
        (1 / (N : ℝ)) * ∑ j : Fin N, expectDist (iidDist Q m) (fun u => (iidChannel WY m u).pmf y) := by
      calc ∑ c, μ.pmf c * ((1 / (N : ℝ)) * ∑ j : Fin N, (iidChannel WY m (c j)).pmf y)
          = (1 / (N : ℝ)) * ∑ j : Fin N, ∑ c, μ.pmf c * (iidChannel WY m (c j)).pmf y := by
            rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            have hm := expectDist_map_t2 μ (fun c => c j) (fun u => (iidChannel WY m u).pmf y)
            rw [iidDist_map_coord_t2] at hm; exact hm.symm
    rw [h1]
    have h2 : expectDist (iidDist Q m) (fun u => (iidChannel WY m u).pmf y) = (iidDist PY m).pmf y := by
      unfold expectDist iidDist iidChannel; dsimp only
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun (i : Fin m) (u : U') => Q.pmf u * (WY u).pmf (y i)]
      rfl
    rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  have hsum_g : expectDist μ (fun c => ∑ y : Fin m → α, (codebookMixture hN (iidChannel WY m) c).pmf y * g y) =
      (m : ℝ) * klDivergence PY P := by
    unfold expectDist
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hre : ∀ y, ∑ c, μ.pmf c * ((codebookMixture hN (iidChannel WY m) c).pmf y * g y) =
        (iidDist PY m).pmf y * g y := fun y => by
      have : ∑ c, μ.pmf c * ((codebookMixture hN (iidChannel WY m) c).pmf y * g y) =
          (∑ c, μ.pmf c * (codebookMixture hN (iidChannel WY m) c).pmf y) * g y := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [this]; exact congrArg (· * g y) (hmean y)
    simp_rw [hre]
    rw [← klDivergence_iidDist_t2 PY P m hac]
    unfold klDivergence; refine Finset.sum_congr rfl fun y _ => by
      dsimp only [g]
      by_cases h0 : (iidDist PY m).pmf y ≤ 0
      · simp [h0, le_antisymm h0 ((iidDist PY m).nonneg y)]
      · simp [h0]
  rw [← hsum_g, add_comm]
  unfold expectDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only
  by_cases hc : μ.pmf c = 0
  · change μ.pmf c * _ = μ.pmf c * _ + μ.pmf c * _; simp [hc]
  · change μ.pmf c * _ = μ.pmf c * _ + μ.pmf c * _
    rw [hpoint c (lt_of_le_of_ne (μ.nonneg c) (Ne.symm hc))]; ring

/-- Helper: `log₂ (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc) / (n + 1) → R + Rc`. -/
lemma tendsto_rate_prod_floorPow2 {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    Tendsto (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ)) *
        log2 ((floorPow2 (n + 1) R * floorPow2 (n + 1) Rc : ℕ) : ℝ))
      atTop (𝓝 (R + Rc)) := by
  have h1 := tendsto_rate_floorPow2 hR
  have h2 := tendsto_rate_floorPow2 hRc
  have hadd := h1.add h2
  refine hadd.congr fun n => ?_
  have hM : (0 : ℝ) < (floorPow2 (n + 1) R : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) hR
  have hK : (0 : ℝ) < (floorPow2 (n + 1) Rc : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) hRc
  rw [Nat.cast_mul, log2_mul_t2 hM.ne' hK.ne']; ring

/-- Helper: `m * exp(-β m) → 0` for `β > 0`. -/
lemma tendsto_mul_exp_neg {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-β * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun n : ℕ => (β * ((n + 1 : ℕ) : ℝ)) ^ 1 * Real.exp (-(β * ((n + 1 : ℕ) : ℝ))))
      atTop (𝓝 0) :=
    h1.comp ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hβ)
  have h3 := h2.const_mul (1 / β)
  rw [mul_zero] at h3
  refine h3.congr fun n => ?_
  rw [pow_one, neg_mul]; field_simp [hβ.ne']

/-- Helper: `binaryEntropy (f n) → 0` when `0 ≤ f n ≤ 1` and `f n → 0`. -/
lemma tendsto_binaryEntropy_zero {f : ℕ → ℝ} (hf0 : ∀ᶠ n in atTop, 0 ≤ f n)
    (hf1 : ∀ᶠ n in atTop, f n ≤ 1) (ht : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => binaryEntropy (f n)) atTop (𝓝 0) := by
  have h := (binaryEntropy_continuousOn 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f ht
      ((hf0.and hf1).mono fun n ⟨h0, h1⟩ => ⟨h0, h1⟩))
  have h0 : binaryEntropy 0 = 0 := by simp [binaryEntropy, negPLogP, log2]
  rw [h0] at h
  exact h

private lemma ereal_le_coe_of_forall_pos_add {x : EReal} {a : ℝ}
    (h : ∀ ε > 0, x ≤ ((a + ε : ℝ) : EReal)) : x ≤ (a : EReal) := by
  cases x with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (EReal.coe_lt_top _).not_ge
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε => EReal.coe_le_coe_iff.mp (h ε hε))

private lemma klDivergence_self_t2 {α : Type*} [Fintype α] (P : ProbDist α) :
    klDivergence P P = 0 := by
  unfold klDivergence
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : P.pmf a ≤ 0
  · rw [ite_eq_left ha]
  · have hne : P.pmf a ≠ 0 := (lt_of_not_ge ha).ne'
    rw [ite_eq_right ha, div_self hne, log2_one_t2, mul_zero]

private lemma binaryEntropy_mono_t2 {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1 / 2) (hab : a ≤ b) :
    binaryEntropy a ≤ binaryEntropy b :=
  binaryEntropy_strictMonoOn.monotoneOn ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

/-- **Core random-codebook achievability for `R > 0`**:
Given a Markov chain `J'` on `α × U' × α` with `J'_X = P`, `AbsCont J'_Y P`, and
**strict** rate slack `I(X'; U') < R`:
1. `(E_{J'}[d], KL(J'_Y ‖ P) + [I(Y'; U') - (R + Rc)]_+)` is achievable under `dmsPerRKL`.
2. If in addition `KL(J'_Y ‖ P) = 0` and `I(Y'; U') < R + Rc`, then `(E_{J'}[d], 0)` is achievable
   under `dmsPerURKL`. -/
lemma dms_rkl_achievability_strict {α U' : Type*} [Fintype α] [Fintype U']
    (P : ProbDist α) (d : α → α → ℝ) {R Rc : ℝ} (hR : 0 < R) (hRc : 0 ≤ Rc)
    (J' : ProbDist (α × U' × α))
    (hX : J'.map (fun t => t.1) = P)
    (hMC : IsMarkovChain J')
    (hac : AbsCont (J'.map (fun t => t.2.2)) P)
    (hIX_lt : mutualInfo (J'.map (fun t => (t.1, t.2.1))) < R) :
    DmsAchievable P d (dmsPerRKL P) R Rc ⊤ hRc (expectDist J' (fun t => d t.1 t.2.2))
      (klDivergence (J'.map (fun t => t.2.2)) P +
        max (mutualInfo (J'.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0) ∧
    (klDivergence (J'.map (fun t => t.2.2)) P = 0 →
      mutualInfo (J'.map (fun t => (t.2.2, t.2.1))) < R + Rc →
      DmsAchievable P d (dmsPerURKL P) R Rc ⊤ hRc (expectDist J' (fun t => d t.1 t.2.2)) 0) := by
  let Q := J'.map (fun t => t.2.1)
  let WX := condChannelX J'
  let WY := condChannelY J'
  let PY := J'.map (fun t => t.2.2)
  have hWX_out : outputMarginal Q WX = P := (outputMarginal_condChannelX J').trans hX
  have hWY_out : outputMarginal Q WY = PY := outputMarginal_condChannelY J'
  have hIX_ch : mutualInfo (jointOfChannel Q WX) < R := by
    rw [jointOfChannel_condChannelX]
    have hsw : J'.map (fun t => (t.2.1, t.1)) = (J'.map (fun t => (t.1, t.2.1))).map Prod.swap := by
      rw [map_comp_eq]; rfl
    rw [hsw, mutualInfo_swap]; exact hIX_lt
  have hIY_ch : mutualInfo (jointOfChannel Q WY) = mutualInfo (J'.map (fun t => (t.2.2, t.2.1))) := by
    rw [jointOfChannel_condChannelY]
    have hsw : J'.map (fun t => (t.2.1, t.2.2)) = (J'.map (fun t => (t.2.2, t.2.1))).map Prod.swap := by
      rw [map_comp_eq]; rfl
    rw [hsw, mutualInfo_swap]
  have hD0_eq : expectDist Q (fun u => expectDist ((WX u).prod (WY u)) (fun p => d p.1 p.2)) =
      expectDist J' (fun t => d t.1 t.2.2) := by
    rw [isMarkovChain_iff_poly] at hMC
    unfold expectDist
    have hsum : ∑ u : U', Q.pmf u * ∑ p : α × α, ((WX u).prod (WY u)).pmf p * d p.1 p.2 =
        ∑ t : α × U' × α, J'.pmf t * d t.1 t.2.2 := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      calc ∑ u : U', Q.pmf u * ∑ x : α, ∑ y : α, (WX u).pmf x * (WY u).pmf y * d x y
          = ∑ u : U', ∑ x : α, ∑ y : α, (Q.pmf u * (WX u).pmf x * (WY u).pmf y) * d x y := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ x : α, ∑ u : U', ∑ y : α, J'.pmf (x, u, y) * d x y := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun y _ => ?_
            congr 1
            by_cases hu : Q.pmf u = 0
            · rw [hu, zero_mul, zero_mul]
              have hle : J'.pmf (x, u, y) ≤ Q.pmf u := by
                unfold Q ProbDist.map; dsimp only
                have h1 : J'.pmf (x, u, y) ≤ ∑ t : α × U' × α, if t.2.1 = u then J'.pmf t else 0 := by
                  calc J'.pmf (x, u, y) = if (x, u, y).2.1 = u then J'.pmf (x, u, y) else 0 := by simp
                    _ ≤ _ := Finset.single_le_sum (f := fun t : α × U' × α => if t.2.1 = u then J'.pmf t else 0)
                        (fun t _ => by split_ifs <;> [exact J'.nonneg t; exact le_rfl]) (Finset.mem_univ _)
                exact h1.trans (Finset.sum_le_sum fun t _ => by by_cases h : t.2.1 = u <;> simp [h])
              exact (le_antisymm (hle.trans hu.le) (J'.nonneg _)).symm
            · have hwx : (WX u).pmf x = (J'.map (fun t => (t.1, t.2.1))).pmf (x, u) / Q.pmf u := by
                unfold WX condChannelX; rw [dif_neg hu]
              have hwy : (WY u).pmf y = (J'.map (fun t => (t.2.2, t.2.1))).pmf (y, u) / Q.pmf u := by
                unfold WY condChannelY; rw [dif_neg hu]
              rw [hwx, hwy]
              have hmc := hMC x u y
              have hne : Q.pmf u ≠ 0 := hu
              field_simp [hne]; linarith
    exact hsum
  -- Uniform bound `B ≥ 0` on `|d a b|` and `pmin > 0` on `supp(P)`
  let B : ℝ := (∑ p : α × α, |d p.1 p.2|) + 1
  have hB0 : 0 < B := by positivity
  have hB : ∀ a b, |d a b| ≤ B := fun a b => by
    have hle : |d a b| ≤ ∑ p : α × α, |d p.1 p.2| :=
      Finset.single_le_sum (f := fun p : α × α => |d p.1 p.2|) (fun p _ => abs_nonneg _) (Finset.mem_univ (a, b))
    linarith
  obtain ⟨pmin, hpmin_pos, hpmin_le1, hpmin⟩ := exists_pmf_pos_min P
  -- Exponential decay of `E[KL(G ‖ P^{⊗m})]` by Lemma 4(ii)
  obtain ⟨βx, hβx_pos, Cx, hCx_pos, hExpX⟩ :=
    kl_soft_covering_part2_exp_decay_asymp Q WX (fun n => floorPow2 (n + 1) R)
      (fun n => floorPow2_pos (n + 1) hR.le) hIX_ch (tendsto_rate_floorPow2 hR.le)
  -- Thresholds `t1 n = √(Cx' exp(-βx (n+1) / 2))` and `t2 n = √(B / √(n+1))`
  let Cx' : ℝ := Real.sqrt (Real.log 2 / 2 * Cx) + 1
  have hCx'_pos : 0 < Cx' := by positivity
  let t1 : ℕ → ℝ := fun n => Real.sqrt (Cx' * Real.exp (-(βx / 2) * ((n + 1 : ℕ) : ℝ)))
  let t2 : ℕ → ℝ := fun n => Real.sqrt (B / Real.sqrt ((n + 1 : ℕ) : ℝ))
  have ht1_pos : ∀ n, 0 < t1 n := fun n => Real.sqrt_pos.mpr (by positivity)
  have ht2_pos : ∀ n, 0 < t2 n := fun n => Real.sqrt_pos.mpr (by positivity)
  have ht1_lim : Tendsto t1 atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Cx' * Real.exp (-(βx / 2) * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ => -(βx / 2) * ((n + 1 : ℕ) : ℝ)) atTop atBot := by
        have := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by linarith : 0 < βx / 2)
        have hneg := tendsto_neg_atTop_atBot.comp this
        exact hneg.congr fun n => by simp [neg_mul]
      have h := (Real.tendsto_exp_atBot.comp harg).const_mul Cx'
      rwa [mul_zero] at h
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rwa [Real.sqrt_zero] at h2
  have ht2_lim : Tendsto t2 atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => B / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rwa [Real.sqrt_zero] at h2
  have hmt1_lim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * t1 n) atTop (𝓝 0) := by
    have hbeta : 0 < βx / 4 := by linarith
    have h0 := (tendsto_mul_exp_neg hbeta).const_mul (Real.sqrt Cx')
    rw [mul_zero] at h0
    refine h0.congr fun n => ?_
    dsimp only [t1]
    rw [Real.sqrt_mul hCx'_pos.le, ← Real.exp_half]
    have heq : -(βx / 2) * ((n + 1 : ℕ) : ℝ) / 2 = -(βx / 4) * ((n + 1 : ℕ) : ℝ) := by ring
    rw [heq]; ring
  -- Eventually `t1 n + t2 n < 1/2`, and for every such `n` we extract a deterministic codebook `c_n`
  have hgood_ev : ∀ᶠ n : ℕ in atTop,
      ∃ c : Fin (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc) → (Fin (n + 1) → U'),
        tvDistance ((likelihoodDmsCode WX WY (n + 1) hR.le hRc c).jointLaw P hRc)
          (idealJoint WX WY (n + 1) hR.le hRc c) ≤ t1 n ∧
        (1 / ((n + 1 : ℕ) : ℝ)) * expectDist (idealJoint WX WY (n + 1) hR.le hRc c)
          (fun t => ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)) ≤
          expectDist J' (fun t => d t.1 t.2.2) + t2 n ∧
        klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le) (floorPow2_pos (n + 1) hRc))
            (iidChannel WY (n + 1)) c) (iidDist P (n + 1)) ≤
          (1 - t1 n - t2 n)⁻¹ *
            expectDist (iidDist (iidDist Q (n + 1)) (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc))
              (fun c' => klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le)
                (floorPow2_pos (n + 1) hRc)) (iidChannel WY (n + 1)) c') (iidDist P (n + 1))) := by
    have hsmall : ∀ᶠ n in atTop, t1 n + t2 n < 1 / 2 :=
      (ht1_lim.add ht2_lim).eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hExpX, hsmall] with n hEx hsm
    let m := n + 1
    let M := floorPow2 m R
    let K := floorPow2 m Rc
    let hM := floorPow2_pos m hR.le
    let hK := floorPow2_pos m hRc
    let μ := iidDist (iidDist Q m) (M * K)
    let f1 : (Fin (M * K) → (Fin m → U')) → ℝ := fun c =>
      tvDistance ((likelihoodDmsCode WX WY m hR.le hRc c).jointLaw P hRc)
        (idealJoint WX WY m hR.le hRc c)
    let f2 : (Fin (M * K) → (Fin m → U')) → ℝ := fun c =>
      max ((1 / (m : ℝ)) * expectDist (idealJoint WX WY m hR.le hRc c)
        (fun t => ∑ i : Fin m, d (t.1 i) (t.2.2 i)) - expectDist J' (fun t => d t.1 t.2.2)) 0
    let f3 : (Fin (M * K) → (Fin m → U')) → ℝ := fun c =>
      klDivergence (codebookMixture (Nat.mul_pos hM hK) (iidChannel WY m) c) (iidDist P m)
    have hf1_nn : ∀ c, 0 ≤ f1 c := fun _ => tvDistance_nonneg _ _
    have hf2_nn : ∀ c, 0 ≤ f2 c := fun _ => le_max_right _ _
    have hf3_nn : ∀ c, 0 ≤ f3 c := fun c => by
      refine klDivergence_nonneg _ _ ?_
      intro y hPy
      change ∏ i : Fin m, P.pmf (y i) = 0 at hPy
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hPy
      change (1 / ((M * K : ℕ) : ℝ)) * ∑ j : Fin (M * K), (iidChannel WY m (c j)).pmf y = 0
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun j _ =>
        Finset.prod_eq_zero (Finset.mem_univ i) (absCont_condChannelY J' (c j i) (y i) (hac (y i) hi))
    have hEf1 : expectDist μ f1 ≤ (t1 n) ^ 2 := by
      have htv := expect_tv_likelihoodCode_le Q WX WY m hR.le hRc
      rw [hWX_out] at htv
      rw [hWX_out] at hEx
      have hsq : (t1 n) ^ 2 = Cx' * Real.exp (-(βx / 2) * (m : ℝ)) :=
        Real.sq_sqrt (by positivity)
      rw [hsq]
      calc expectDist μ f1
          ≤ Real.sqrt ((Real.log 2 / 2) * (Cx * Real.exp (-βx * (m : ℝ)))) :=
            htv.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEx (by positivity)))
        _ = Real.sqrt (Real.log 2 / 2 * Cx) * Real.exp (-(βx / 2) * (m : ℝ)) := by
            rw [← mul_assoc, Real.sqrt_mul (by positivity), ← Real.exp_half]
            congr 2; ring
        _ ≤ Cx' * Real.exp (-(βx / 2) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (by dsimp only [Cx']; linarith) (Real.exp_pos _).le
    have hEf2 : expectDist μ f2 ≤ (t2 n) ^ 2 := by
      have hsq : (t2 n) ^ 2 = B / Real.sqrt (m : ℝ) := Real.sq_sqrt (by positivity)
      rw [hsq]; dsimp only [f2]; rw [← hD0_eq]
      exact expect_ideal_distortion_excess_le Q WX WY d n hR.le hRc hB0.le hB
    have hfrac1 : expectDist μ f1 / t1 n ≤ t1 n := by
      rw [div_le_iff₀ (ht1_pos n)]; simpa [sq] using hEf1
    have hfrac2 : expectDist μ f2 / t2 n ≤ t2 n := by
      rw [div_le_iff₀ (ht2_pos n)]; simpa [sq] using hEf2
    have hfrac : expectDist μ f1 / t1 n + expectDist μ f2 / t2 n < 1 := by linarith
    obtain ⟨c, _, hc1, hc2, hc3⟩ := exists_good_of_three_nonneg μ f1 f2 f3 hf1_nn hf2_nn hf3_nn
      (ht1_pos n) (ht2_pos n) hfrac
    refine ⟨c, hc1, ?_, ?_⟩
    · have : (1 / (m : ℝ)) * expectDist (idealJoint WX WY m hR.le hRc c)
          (fun t => ∑ i : Fin m, d (t.1 i) (t.2.2 i)) - expectDist J' (fun t => d t.1 t.2.2) ≤ t2 n :=
        (le_max_left _ _).trans hc2
      linarith
    · have hden_le : 1 - t1 n - t2 n ≤ 1 - expectDist μ f1 / t1 n - expectDist μ f2 / t2 n := by linarith
      have hden_pos : 0 < 1 - t1 n - t2 n := by linarith
      have hinv_le : (1 - expectDist μ f1 / t1 n - expectDist μ f2 / t2 n)⁻¹ ≤ (1 - t1 n - t2 n)⁻¹ :=
        inv_anti₀ hden_pos hden_le
      have hEf3_nn : 0 ≤ expectDist μ f3 := Finset.sum_nonneg fun c' _ => mul_nonneg (μ.nonneg c') (hf3_nn c')
      exact hc3.trans (mul_le_mul_of_nonneg_right hinv_le hEf3_nn)
  -- Build a single deterministic code sequence `C : ∀ n, DmsCode α (n + 1) R Rc ⊤`
  let C : ∀ n : ℕ, DmsCode α (n + 1) R Rc ⊤ := fun n =>
    if h : ∃ c : Fin (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc) → (Fin (n + 1) → U'),
        tvDistance ((likelihoodDmsCode WX WY (n + 1) hR.le hRc c).jointLaw P hRc)
          (idealJoint WX WY (n + 1) hR.le hRc c) ≤ t1 n ∧
        (1 / ((n + 1 : ℕ) : ℝ)) * expectDist (idealJoint WX WY (n + 1) hR.le hRc c)
          (fun t => ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)) ≤
          expectDist J' (fun t => d t.1 t.2.2) + t2 n ∧
        klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le) (floorPow2_pos (n + 1) hRc))
            (iidChannel WY (n + 1)) c) (iidDist P (n + 1)) ≤
          (1 - t1 n - t2 n)⁻¹ *
            expectDist (iidDist (iidDist Q (n + 1)) (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc))
              (fun c' => klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le)
                (floorPow2_pos (n + 1) hRc)) (iidChannel WY (n + 1)) c') (iidDist P (n + 1)))
    then likelihoodDmsCode WX WY (n + 1) hR.le hRc h.choose
    else constOutputDmsCode P n hR.le
  -- Common distortion limsup bound for `C`
  have hD_lim : limsup (fun n => (((C n).distortion P d hRc : ℝ) : EReal)) atTop ≤
      ((expectDist J' (fun t => d t.1 t.2.2) : ℝ) : EReal) := by
    have hbound : ∀ᶠ n : ℕ in atTop,
        (C n).distortion P d hRc ≤ expectDist J' (fun t => d t.1 t.2.2) + t2 n + 2 * B * t1 n := by
      filter_upwards [hgood_ev] with n hn
      have hCn : C n = likelihoodDmsCode WX WY (n + 1) hR.le hRc hn.choose := dite_eq_left hn
      obtain ⟨h1, h2, _⟩ := hn.choose_spec
      rw [hCn]
      have hdtv : |(likelihoodDmsCode WX WY (n + 1) hR.le hRc hn.choose).distortion P d hRc -
          (1 / ((n + 1 : ℕ) : ℝ)) * expectDist (idealJoint WX WY (n + 1) hR.le hRc hn.choose)
            (fun t => ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i))| ≤
          2 * B * tvDistance ((likelihoodDmsCode WX WY (n + 1) hR.le hRc hn.choose).jointLaw P hRc)
            (idealJoint WX WY (n + 1) hR.le hRc hn.choose) := by
        unfold DmsCode.distortion
        have havg_bound : ∀ t : (Fin (n + 1) → α) × (Fin (floorPow2 (n + 1) R) × Fin (floorPow2 (n + 1) Rc)) ×
            (Fin (n + 1) → α), |(1 / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)| ≤ B := fun t => by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))]
          calc (1 / ((n + 1 : ℕ) : ℝ)) * |∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)|
              ≤ (1 / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), |d (t.1 i) (t.2.2 i)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (1 / ((n + 1 : ℕ) : ℝ)) * ∑ _i : Fin (n + 1), B :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hB _ _) (by positivity)
            _ = B := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        have h1eq : (1 / ((n + 1 : ℕ) : ℝ)) * expectDist ((likelihoodDmsCode WX WY (n + 1) hR.le hRc hn.choose).jointLaw P hRc)
            (fun t => ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)) =
            expectDist ((likelihoodDmsCode WX WY (n + 1) hR.le hRc hn.choose).jointLaw P hRc)
              (fun t => (1 / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)) := by
          unfold expectDist; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have h2eq : (1 / ((n + 1 : ℕ) : ℝ)) * expectDist (idealJoint WX WY (n + 1) hR.le hRc hn.choose)
            (fun t => ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)) =
            expectDist (idealJoint WX WY (n + 1) hR.le hRc hn.choose)
              (fun t => (1 / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)) := by
          unfold expectDist; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [h1eq, h2eq]
        exact abs_expectDist_sub_le_tv _ _ _ havg_bound
      have hdiff := (abs_le.mp hdtv).2
      have h2B := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * B)
      linarith
    have hlim_rhs : Tendsto (fun n => expectDist J' (fun t => d t.1 t.2.2) + t2 n + 2 * B * t1 n)
        atTop (𝓝 (expectDist J' (fun t => d t.1 t.2.2))) := by
      have h1 : Tendsto (fun n => expectDist J' (fun t => d t.1 t.2.2) + t2 n)
          atTop (𝓝 (expectDist J' (fun t => d t.1 t.2.2) + 0)) :=
        tendsto_const_nhds.add ht2_lim
      rw [add_zero] at h1
      have h2 := h1.add (ht1_lim.const_mul (2 * B))
      rwa [mul_zero, add_zero] at h2
    exact limsup_coe_le_of_tendsto hbound hlim_rhs
  -- Common `AbsCont` & KL transfer for any `n` with `hn : ∃ c, ...`
  have hKL_transfer : ∀ n (hn : ∃ c : Fin (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc) → (Fin (n + 1) → U'),
        tvDistance ((likelihoodDmsCode WX WY (n + 1) hR.le hRc c).jointLaw P hRc)
          (idealJoint WX WY (n + 1) hR.le hRc c) ≤ t1 n ∧
        (1 / ((n + 1 : ℕ) : ℝ)) * expectDist (idealJoint WX WY (n + 1) hR.le hRc c)
          (fun t => ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)) ≤
          expectDist J' (fun t => d t.1 t.2.2) + t2 n ∧
        klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le) (floorPow2_pos (n + 1) hRc))
            (iidChannel WY (n + 1)) c) (iidDist P (n + 1)) ≤
          (1 - t1 n - t2 n)⁻¹ *
            expectDist (iidDist (iidDist Q (n + 1)) (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc))
              (fun c' => klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le)
                (floorPow2_pos (n + 1) hRc)) (iidChannel WY (n + 1)) c') (iidDist P (n + 1)))),
      AbsCont ((C n).outputDist P hRc) (iidDist P (n + 1)) ∧
      klDivergence ((C n).outputDist P hRc) (iidDist P (n + 1)) ≤
        (1 - t1 n - t2 n)⁻¹ *
          (((n + 1 : ℕ) : ℝ) * klDivergence PY P +
            expectDist (iidDist (iidDist Q (n + 1)) (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc))
              (fun c' => klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le)
                (floorPow2_pos (n + 1) hRc)) (iidChannel WY (n + 1)) c') (iidDist PY (n + 1)))) +
        ((n + 1 : ℕ) : ℝ) * t1 n * (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin)) +
        binaryEntropy (tvDistance ((C n).outputDist P hRc)
          (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le) (floorPow2_pos (n + 1) hRc))
            (iidChannel WY (n + 1)) hn.choose)) := by
    intro n hn
    have hCn : C n = likelihoodDmsCode WX WY (n + 1) hR.le hRc hn.choose := dite_eq_left hn
    obtain ⟨h1, _, h3⟩ := hn.choose_spec
    set F := codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le) (floorPow2_pos (n + 1) hRc))
      (iidChannel WY (n + 1)) hn.choose
    have hac_Cn : AbsCont ((C n).outputDist P hRc) (iidDist P (n + 1)) := by
      rw [hCn]
      exact likelihoodDmsCode_outputDist_absCont P WX WY (n + 1) hR.le hRc hn.choose
        (fun u y hPy => absCont_condChannelY J' u y (hac y hPy))
    have hac_F : AbsCont F (iidDist P (n + 1)) := by
      intro y hPy
      change ∏ i : Fin (n + 1), P.pmf (y i) = 0 at hPy
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hPy
      change (1 / _) * ∑ j, (iidChannel WY (n + 1) (hn.choose j)).pmf y = 0
      rw [mul_eq_zero]; right
      exact Finset.sum_eq_zero fun j _ =>
        Finset.prod_eq_zero (Finset.mem_univ i) (absCont_condChannelY J' (hn.choose j i) (y i) (hac (y i) hi))
    have htv_Y : tvDistance ((C n).outputDist P hRc) F ≤ t1 n := by
      rw [hCn]
      exact (tvDistance_likelihoodCode_outputDist_le P WX WY (n + 1) hR.le hRc hn.choose).trans h1
    have hkl_diff := abs_klDivergence_iid_sub_le_tv P (n + 1) ((C n).outputDist P hRc) F
      hac_Cn hac_F hpmin_pos hpmin_le1 hpmin
    have hdecomp := expect_kl_idealOutput_decomp' P Q WY (n + 1)
      (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc)
      (Nat.mul_pos (floorPow2_pos (n + 1) hR.le) (floorPow2_pos (n + 1) hRc))
      (by rwa [hWY_out])
    rw [hWY_out] at hdecomp
    rw [hdecomp] at h3
    have hcoeff_nn : 0 ≤ log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin) := by
      have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
        have : Nonempty α := by
          by_contra h; rw [not_nonempty_iff] at h
          have := P.sum_one; simp at this
        exact_mod_cast Fintype.card_pos (α := α)
      have hlog1 : 0 ≤ log2 (Fintype.card α : ℝ) := by
        unfold log2; exact div_nonneg (Real.log_nonneg hcard_ge1) (Real.log_pos (by norm_num)).le
      have hlog2 : log2 pmin ≤ 0 := by
        unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpmin_pos.le hpmin_le1) (Real.log_pos (by norm_num)).le
      linarith
    have hmul_le : ((n + 1 : ℕ) : ℝ) * tvDistance ((C n).outputDist P hRc) F *
        (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin)) ≤
        ((n + 1 : ℕ) : ℝ) * t1 n * (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htv_Y (by positivity)) hcoeff_nn
    refine ⟨hac_Cn, ?_⟩
    have := (abs_le.mp hkl_diff).2
    linarith
  -- Part 1: Normalized reverse KL achievability
  refine ⟨⟨C, hD_lim, ?_⟩, ?_⟩
  · -- Show `limsup dmsPerRKL (C n) ≤ KL(PY ‖ P) + [I(Y'; U') - (R + Rc)]_+`
    have hpart1 := kl_soft_covering_part1_limsup Q WY
      (fun n => floorPow2 (n + 1) R * floorPow2 (n + 1) Rc)
      (fun n => Nat.mul_pos (floorPow2_pos (n + 1) hR.le) (floorPow2_pos (n + 1) hRc))
      (tendsto_rate_prod_floorPow2 hR.le hRc)
    rw [hWY_out, hIY_ch] at hpart1
    -- For every `ε > 0`, eventually `dmsPerRKL (C n) ≤ target + ε`
    set target := klDivergence PY P + max (mutualInfo (J'.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0
    refine ereal_le_coe_of_forall_pos_add fun ε hε => ?_
    have htarget_nn : 0 ≤ target :=
      add_nonneg (klDivergence_nonneg PY P hac) (le_max_right _ _)
    -- Pick `δ > 0` small enough that `(1 - 2δ)⁻¹ * (target + δ) + δ ≤ target + ε`
    have hinv_tendsto : Tendsto (fun n : ℕ => (1 - t1 n - t2 n)⁻¹) atTop (𝓝 1) := by
      have hden : Tendsto (fun n : ℕ => 1 - t1 n - t2 n) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n => 1 - t1 n) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub ht1_lim
        rw [sub_zero] at h1
        have h2 := h1.sub ht2_lim; rwa [sub_zero] at h2
      have := hden.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
      rwa [inv_one] at this
    have htail_lim : Tendsto (fun n : ℕ =>
        t1 n * (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin)) + (1 / ((n + 1 : ℕ) : ℝ)) * 1)
        atTop (𝓝 0) := by
      have h1 := ht1_lim.mul_const (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin))
      rw [zero_mul] at h1
      have h2 : Tendsto (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ)) * (1 : ℝ)) atTop (𝓝 0) := by
        simp_rw [mul_one]
        exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h3 := h1.add h2; rwa [add_zero] at h3
    -- Choose `δ > 0` with `δ ≤ min (ε / 4) 1` and `δ * (target + 2) ≤ ε / 4`
    let δ : ℝ := min (min (ε / 4) 1) (ε / (4 * (target + 2)))
    have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
    have hEv_sc := eventually_le_of_limsup_le hδ_pos hpart1
    have hEv_inv : ∀ᶠ n in atTop, (1 - t1 n - t2 n)⁻¹ ≤ 1 + δ :=
      hinv_tendsto.eventually (ge_mem_nhds (by linarith))
    have hEv_den : ∀ᶠ n in atTop, 0 < 1 - t1 n - t2 n := by
      have hden : Tendsto (fun n : ℕ => 1 - t1 n - t2 n) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n => 1 - t1 n) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub ht1_lim
        rw [sub_zero] at h1
        have h2 := h1.sub ht2_lim; rwa [sub_zero] at h2
      exact hden.eventually (lt_mem_nhds (by norm_num))
    have hEv_tail : ∀ᶠ n in atTop,
        t1 n * (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin)) + (1 / ((n + 1 : ℕ) : ℝ)) * 1 ≤ δ :=
      htail_lim.eventually (ge_mem_nhds hδ_pos)
    apply limsup_le_of_eventually_le
    filter_upwards [hgood_ev, hEv_sc, hEv_inv, hEv_den, hEv_tail] with n hn hsc hinv hden htail
    obtain ⟨hac_Cn, hkl_le⟩ := hKL_transfer n hn
    unfold dmsPerRKL; rw [ite_eq_left hac_Cn]
    have hsc_r : (1 / ((n + 1 : ℕ) : ℝ)) *
        expectDist (iidDist (iidDist Q (n + 1)) (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc))
          (fun c' => klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le)
            (floorPow2_pos (n + 1) hRc)) (iidChannel WY (n + 1)) c') (iidDist PY (n + 1))) ≤
        max (mutualInfo (J'.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 + δ :=
      EReal.coe_le_coe_iff.mp hsc
    have hbe_le1 : binaryEntropy (tvDistance ((C n).outputDist P hRc)
        (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le) (floorPow2_pos (n + 1) hRc))
          (iidChannel WY (n + 1)) hn.choose)) ≤ 1 :=
      InfoTheory.Known.binaryEntropy_le_one (tvDistance_nonneg _ _) (tvDistance_le_one _ _)
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hscaled : (1 / ((n + 1 : ℕ) : ℝ)) * klDivergence ((C n).outputDist P hRc) (iidDist P (n + 1)) ≤
        (1 - t1 n - t2 n)⁻¹ * (target + δ) +
        (t1 n * (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin)) + (1 / ((n + 1 : ℕ) : ℝ)) * 1) := by
      have h1 := mul_le_mul_of_nonneg_left hkl_le (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))
      have h2 : (1 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * klDivergence PY P +
          expectDist (iidDist (iidDist Q (n + 1)) (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc))
            (fun c' => klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le)
              (floorPow2_pos (n + 1) hRc)) (iidChannel WY (n + 1)) c') (iidDist PY (n + 1)))) ≤ target + δ := by
        have hre : (1 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * klDivergence PY P) = klDivergence PY P := by
          field_simp [hm_pos.ne']
        rw [mul_add, hre]; dsimp only [target]; linarith
      have h3 : (1 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * t1 n *
          (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin))) =
          t1 n * (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin)) := by
        field_simp [hm_pos.ne']
      have h4 : (1 / ((n + 1 : ℕ) : ℝ)) *
          binaryEntropy (tvDistance ((C n).outputDist P hRc)
            (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le) (floorPow2_pos (n + 1) hRc))
              (iidChannel WY (n + 1)) hn.choose)) ≤ (1 / ((n + 1 : ℕ) : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hbe_le1 (by positivity)
      calc (1 / ((n + 1 : ℕ) : ℝ)) * klDivergence ((C n).outputDist P hRc) (iidDist P (n + 1))
          ≤ (1 - t1 n - t2 n)⁻¹ * ((1 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * klDivergence PY P +
              expectDist (iidDist (iidDist Q (n + 1)) (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc))
                (fun c' => klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le)
                  (floorPow2_pos (n + 1) hRc)) (iidChannel WY (n + 1)) c') (iidDist PY (n + 1))))) +
            t1 n * (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin)) + (1 / ((n + 1 : ℕ) : ℝ)) * 1 := by
              rw [mul_add, mul_add, h3] at h1
              have hre2 : (1 / ((n + 1 : ℕ) : ℝ)) * ((1 - t1 n - t2 n)⁻¹ *
                  (((n + 1 : ℕ) : ℝ) * klDivergence PY P +
                    expectDist (iidDist (iidDist Q (n + 1)) (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc))
                      (fun c' => klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le)
                        (floorPow2_pos (n + 1) hRc)) (iidChannel WY (n + 1)) c') (iidDist PY (n + 1))))) =
                  (1 - t1 n - t2 n)⁻¹ * ((1 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * klDivergence PY P +
                    expectDist (iidDist (iidDist Q (n + 1)) (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc))
                      (fun c' => klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le)
                        (floorPow2_pos (n + 1) hRc)) (iidChannel WY (n + 1)) c') (iidDist PY (n + 1))))) := by ring
              linarith
        _ ≤ _ := by
              have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hden.le)
              linarith
    have hprod_le : (1 - t1 n - t2 n)⁻¹ * (target + δ) ≤ (1 + δ) * (target + δ) :=
      mul_le_mul_of_nonneg_right hinv (by linarith)
    have hδ_le : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_prod : δ * (target + 2) ≤ ε / 4 := by
      have := min_le_right (min (ε / 4) 1) (ε / (4 * (target + 2)))
      have hpos : 0 < target + 2 := by linarith
      calc δ * (target + 2) ≤ (ε / (4 * (target + 2))) * (target + 2) :=
            mul_le_mul_of_nonneg_right this hpos.le
        _ = ε / 4 := by field_simp [hpos.ne']
    have hδ_sq : δ * δ ≤ δ := by nlinarith
    have hfinal : (1 / ((n + 1 : ℕ) : ℝ)) * klDivergence ((C n).outputDist P hRc) (iidDist P (n + 1)) ≤ target + ε := by
      nlinarith
    exact_mod_cast hfinal
  -- Part 2: Unnormalized reverse KL achievability at `P = 0`
  · intro hKL0 hIY_lt
    refine ⟨C, hD_lim, ?_⟩
    have hIY_ch_lt : mutualInfo (jointOfChannel Q WY) < R + Rc := by rw [hIY_ch]; exact hIY_lt
    obtain ⟨βy, hβy_pos, Cy, hCy_pos, hExpY⟩ :=
      kl_soft_covering_part2_exp_decay_asymp Q WY
        (fun n => floorPow2 (n + 1) R * floorPow2 (n + 1) Rc)
        (fun n => Nat.mul_pos (floorPow2_pos (n + 1) hR.le) (floorPow2_pos (n + 1) hRc))
        hIY_ch_lt (tendsto_rate_prod_floorPow2 hR.le hRc)
    rw [hWY_out] at hExpY
    -- Show `dmsPerURKL (C n) ≤ u n` where `u n → 0`
    let u : ℕ → ℝ := fun n =>
      2 * (Cy * Real.exp (-βy * ((n + 1 : ℕ) : ℝ))) +
      ((n + 1 : ℕ) : ℝ) * t1 n * (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin)) +
      binaryEntropy (min (t1 n) (1 / 2))
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 * (Cy * Real.exp (-βy * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
        have harg : Tendsto (fun n : ℕ => -βy * ((n + 1 : ℕ) : ℝ)) atTop atBot := by
          have := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hβy_pos
          exact (tendsto_neg_atTop_atBot.comp this).congr fun n => by simp [neg_mul]
        have h := ((Real.tendsto_exp_atBot.comp harg).const_mul Cy).const_mul 2
        rwa [mul_zero, mul_zero] at h
      have h2 := hmt1_lim.mul_const (log2 (Fintype.card α : ℝ) + 2 * (-log2 pmin))
      rw [zero_mul] at h2
      have h3 : Tendsto (fun n => binaryEntropy (min (t1 n) (1 / 2))) atTop (𝓝 0) :=
        tendsto_binaryEntropy_zero
          (Eventually.of_forall fun n => le_min (ht1_pos n).le (by norm_num))
          (Eventually.of_forall fun n => (min_le_right _ _).trans (by norm_num))
          (by
            have hmin := ht1_lim.min (tendsto_const_nhds (x := (1 / 2 : ℝ)))
            rwa [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmin)
      have h12 := h1.add h2; rw [add_zero] at h12
      have h123 := h12.add h3; rwa [add_zero] at h123
    have hsmall : ∀ᶠ n in atTop, t1 n + t2 n < 1 / 2 :=
      (ht1_lim.add ht2_lim).eventually (Iio_mem_nhds (by norm_num))
    have hbound : ∀ᶠ n : ℕ in atTop, dmsPerURKL P (n + 1) ((C n).outputDist P hRc) ≤ (u n : EReal) := by
      filter_upwards [hgood_ev, hExpY, hsmall] with n hn hEy hsm
      obtain ⟨hac_Cn, hkl_le⟩ := hKL_transfer n hn
      unfold dmsPerURKL; rw [ite_eq_left hac_Cn]
      rw [hKL0, mul_zero, zero_add] at hkl_le
      have hinv_le2 : (1 - t1 n - t2 n)⁻¹ ≤ 2 := by
        have hden : (1 / 2 : ℝ) < 1 - t1 n - t2 n := by linarith
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hden.le
        simpa using this
      have hden_pos : 0 < 1 - t1 n - t2 n := by linarith
      have hterm1 : (1 - t1 n - t2 n)⁻¹ *
          expectDist (iidDist (iidDist Q (n + 1)) (floorPow2 (n + 1) R * floorPow2 (n + 1) Rc))
            (fun c' => klDivergence (codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le)
              (floorPow2_pos (n + 1) hRc)) (iidChannel WY (n + 1)) c') (iidDist PY (n + 1))) ≤
          2 * (Cy * Real.exp (-βy * ((n + 1 : ℕ) : ℝ))) :=
        (mul_le_mul_of_nonneg_left hEy (inv_nonneg.mpr hden_pos.le)).trans
          (mul_le_mul_of_nonneg_right hinv_le2 (by positivity))
      -- Bound `binaryEntropy τ ≤ binaryEntropy (min (t1 n) (1/2))` since `τ ≤ t1 n ≤ 1/2`
      have hCn : C n = likelihoodDmsCode WX WY (n + 1) hR.le hRc hn.choose := dite_eq_left hn
      set F := codebookMixture (Nat.mul_pos (floorPow2_pos (n + 1) hR.le) (floorPow2_pos (n + 1) hRc))
        (iidChannel WY (n + 1)) hn.choose
      have htv_le : tvDistance ((C n).outputDist P hRc) F ≤ min (t1 n) (1 / 2) := by
        have h1 : tvDistance ((C n).outputDist P hRc) F ≤ t1 n := by
          rw [hCn]
          exact (tvDistance_likelihoodCode_outputDist_le P WX WY (n + 1) hR.le hRc hn.choose).trans hn.choose_spec.1
        exact le_min h1 (by linarith [ht2_pos n])
      have hbe_mono : binaryEntropy (tvDistance ((C n).outputDist P hRc) F) ≤
          binaryEntropy (min (t1 n) (1 / 2)) :=
        binaryEntropy_mono_t2 (tvDistance_nonneg _ _) (min_le_right _ _) htv_le
      exact_mod_cast (by dsimp only [u]; linarith : klDivergence ((C n).outputDist P hRc) (iidDist P (n + 1)) ≤ u n)
    have hlim_le : limsup (fun n => dmsPerURKL P (n + 1) ((C n).outputDist P hRc)) atTop ≤
        limsup (fun n => (u n : EReal)) atTop := Filter.limsup_le_limsup hbound
    have hu_ereal : Tendsto (fun n => (u n : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).tendsto 0 |>.comp hu_lim
    rw [hu_ereal.limsup_eq] at hlim_le
    exact hlim_le

/-! ### 6. Theorem 2 (`thm:dms-rkl`), Proposition 1(b) KL, and Proposition 2(b) -/

/-- **Theorem 2 (`thm:dms-rkl`, achievability):**
For any `R, R_c, P ≥ 0` and any feasible single-letter joint distribution `J` on `α × U × α`,
`dmsDStar P d (dmsPerRKL P) R Rc ⊤ hRc P ≤ E_J[d(X, Y)]`. -/
theorem thm_dms_rkl_operational_achievability {α U : Type*} [Fintype α] [Fintype U]
    (P : ProbDist α) (d : α → α → ℝ) {R Rc Pper : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper)
    (J : ProbDist (α × U × α))
    (hX : J.map (fun t => t.1) = P)
    (hMC : IsMarkovChain J)
    (hac : AbsCont (J.map (fun t => t.2.2)) P)
    (hIX : mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤ R)
    (hP_ineq : klDivergence (J.map (fun t => t.2.2)) P +
      max (mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤ Pper) :
    dmsDStar P d (dmsPerRKL P) R Rc ⊤ hRc Pper ≤ (expectDist J (fun t => d t.1 t.2.2) : EReal) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · exact sInf_le ⟨expectDist J (fun t => d t.1 t.2.2), rfl,
      dms_rkl_achievability_R0 P d hRc J hX hMC hac hIX hP_ineq⟩
  · -- For `R > 0`, show `dmsDStar ≤ E_J[d] + ε` for every `ε > 0` using `etaMixDist`
    refine ereal_le_coe_of_forall_pos_add fun ε hε => ?_
    let D_ind := expectDist ((J.map (fun s => s.1)).prod (J.map (fun s => s.2.2))) (fun p => d p.1 p.2)
    let D_J := expectDist J (fun t => d t.1 t.2.2)
    let η : ℝ := min (1 / 2) (ε / (|D_ind - D_J| + 1))
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let J' := etaMixDist J hη0.le hη1
    have hX' : J'.map (fun t => t.1) = P := (etaMixDist_map_X J hη0.le hη1).trans hX
    have hY' : J'.map (fun t => t.2.2) = J.map (fun t => t.2.2) := etaMixDist_map_Y J hη0.le hη1
    have hMC' : IsMarkovChain J' := etaMixDist_isMarkovChain J hMC hη0.le hη1
    have hac' : AbsCont (J'.map (fun t => t.2.2)) P := by rw [hY']; exact hac
    have hIX' : mutualInfo (J'.map (fun t => (t.1, t.2.1))) < R := by
      rw [etaMixDist_mutualInfo_X J hη0.le hη1]
      nlinarith [mutualInfo_nonneg (J.map (fun t => (t.1, t.2.1)))]
    have hP' : klDivergence (J'.map (fun t => t.2.2)) P +
        max (mutualInfo (J'.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤ Pper := by
      rw [hY', etaMixDist_mutualInfo_Y J hη0.le hη1]
      have hIY_le : (1 - η) * mutualInfo (J.map (fun t => (t.2.2, t.2.1))) ≤
          mutualInfo (J.map (fun t => (t.2.2, t.2.1))) := by
        nlinarith [mutualInfo_nonneg (J.map (fun t => (t.2.2, t.2.1)))]
      have hmax : max ((1 - η) * mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤
          max (mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 :=
        max_le_max_right 0 (by linarith)
      linarith
    have hach := (dms_rkl_achievability_strict P d hR_pos hRc J' hX' hMC' hac' hIX').1
    obtain ⟨C, hD_lim, hP_lim⟩ := hach
    have hach_P : DmsAchievable P d (dmsPerRKL P) R Rc ⊤ hRc (expectDist J' (fun t => d t.1 t.2.2)) Pper :=
      ⟨C, hD_lim, hP_lim.trans (by exact_mod_cast hP')⟩
    have hD'_le : expectDist J' (fun t => d t.1 t.2.2) ≤ D_J + ε := by
      rw [etaMixDist_expectDist J d hη0.le hη1]
      have hdiff : (1 - η) * D_J + η * D_ind - D_J = η * (D_ind - D_J) := by ring
      have hbound : η * (D_ind - D_J) ≤ ε := by
        calc η * (D_ind - D_J) ≤ η * |D_ind - D_J| := mul_le_mul_of_nonneg_left (le_abs_self _) hη0.le
          _ ≤ (ε / (|D_ind - D_J| + 1)) * (|D_ind - D_J| + 1) :=
              mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _) (by positivity)
          _ = ε := by field_simp [show |D_ind - D_J| + 1 ≠ 0 by positivity]
      linarith
    calc dmsDStar P d (dmsPerRKL P) R Rc ⊤ hRc Pper
        ≤ (expectDist J' (fun t => d t.1 t.2.2) : EReal) := sInf_le ⟨_, rfl, hach_P⟩
      _ ≤ ((D_J + ε : ℝ) : EReal) := by exact_mod_cast hD'_le

/-- **Theorem 2 (`thm:dms-rkl`, full operational coding theorem):**
For every finite-alphabet DMS `P`, distortion `d`, and `R, R_c, P ≥ 0` with `R_d = ∞`,
the operational distortion-rate-perception function under normalized reverse KL equals the
single-letter minimum `dmsRklOpt P d R Rc P`, and the minimum is attained. -/
theorem thm_dms_rkl_full {α : Type*} [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    {R Rc Pper : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper)
    (hCara : CitedCaratheodory α d) :
    dmsDStar P d (dmsPerRKL P) R Rc ⊤ hRc Pper = (dmsRklOpt P d R Rc Pper : EReal) ∧
    ∃ J : ProbDist (α × Fin (2 * Fintype.card α + 1) × α),
      DmsRklFeasible P R Rc Pper J ∧
      expectDist J (fun t => d t.1 t.2.2) = dmsRklOpt P d R Rc Pper := by
  obtain ⟨Jstar, hfeas, hatt⟩ := dmsRklOpt_attained P d hR hRc hP
  refine ⟨le_antisymm ?_ (thm_dms_rkl_operational_converse P d hR hRc hP hCara), ⟨Jstar, hfeas, hatt⟩⟩
  rw [← hatt]
  exact thm_dms_rkl_operational_achievability P d hR hRc hP Jstar hfeas.1 hfeas.2.1 hfeas.2.2.1
    hfeas.2.2.2.1 hfeas.2.2.2.2

/-- **Proposition 1(b) (`prop:bss`, normalized reverse KL closed form):**
For the binary symmetric source `X ~ Bern(1/2)` with Hamming distortion,
`D^*_{RKL}(R, R_c, P) = h_2⁻¹((1 - R)_+) * h_2⁻¹((1 - R - R_c - P)_+)`. -/
theorem prop_bss_rkl_full {R Rc Pper : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper)
    (hCara : CitedCaratheodory Bool (fun x y => if x ≠ y then (1 : ℝ) else 0)) :
    dmsDStar (ProbDist.uniform (α := Bool)) (fun x y => if x ≠ y then (1 : ℝ) else 0)
      (dmsPerRKL (ProbDist.uniform (α := Bool))) R Rc ⊤ hRc Pper =
      ((binaryConv (invBinaryEntropy (max (1 - R) 0))
        (invBinaryEntropy (max (1 - R - Rc - Pper) 0)) : ℝ) : EReal) := by
  let P := ProbDist.uniform (α := Bool)
  let d : Bool → Bool → ℝ := fun x y => if x ≠ y then 1 else 0
  obtain ⟨heq, Jstar, hfeas, hatt⟩ := thm_dms_rkl_full P d hR hRc hP hCara
  rw [heq]; congr 1
  apply le_antisymm
  · -- Upper bound from `bss_rkl_achievability`
    obtain ⟨J, hX, hY, hMC, hIX, hP_ineq, hd⟩ := bss_rkl_achievability hR hRc hP
    have hac : AbsCont (J.map (fun t => t.2.2)) P := by rw [hY]; exact fun _ h => h
    have hle := thm_dms_rkl_operational_achievability P d hR hRc hP J hX hMC hac hIX hP_ineq
    rw [heq] at hle
    have hle_r : dmsRklOpt P d R Rc Pper ≤ expectDist J (fun t => d t.1 t.2.2) :=
      EReal.coe_le_coe_iff.mp hle
    have hd_eq : expectDist J (fun t => d t.1 t.2.2) = ∑ t, if t.1 ≠ t.2.2 then J.pmf t else 0 := by
      unfold expectDist d; exact Finset.sum_congr rfl fun t _ => by by_cases h : t.1 ≠ t.2.2 <;> simp [h]
    rw [hd_eq, hd] at hle_r; exact hle_r
  · -- Lower bound from `bss_rkl_converse`
    rw [← hatt]
    have hconv := bss_rkl_converse Jstar hfeas.1 hfeas.2.1 hfeas.2.2.2.1 hfeas.2.2.2.2
    have hd_eq : expectDist Jstar (fun t => d t.1 t.2.2) = ∑ t, if t.1 ≠ t.2.2 then Jstar.pmf t else 0 := by
      unfold expectDist d; exact Finset.sum_congr rfl fun t _ => by by_cases h : t.1 ≠ t.2.2 <;> simp [h]
    rw [hd_eq]; exact hconv

/-- **Proposition 2(b) (`prop:collapse`, unnormalized reverse KL collapse):**
For every finite-alphabet DMS `P`, distortion `d`, `R, R_c ≥ 0`, and every finite `Pper ≥ 0`,
`D^*_{uRKL}(R, R_c, Pper) = D_perf(R, R_c)`. -/
theorem prop_collapse_b_full {α : Type*} [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    {R Rc Pper : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper)
    (hCara : CitedCaratheodory α d) :
    dmsDStar P d (dmsPerURKL P) R Rc ⊤ hRc Pper = (dmsDPerf P d R Rc : EReal) := by
  apply le_antisymm
  · -- Achievability at `P = 0`, which implies achievability at any `Pper ≥ 0`
    obtain ⟨Jstar, hfeas, hatt⟩ := dmsRklOpt_attained P d hR hRc le_rfl
    have hle0 : dmsDStar P d (dmsPerURKL P) R Rc ⊤ hRc 0 ≤ (dmsDPerf P d R Rc : EReal) := by
      unfold dmsDPerf; rw [← hatt]
      rcases eq_or_lt_of_le hR with rfl | hR_pos
      · exact sInf_le ⟨_, rfl, dms_urkl_achievability_R0 P d hRc Jstar hfeas.1 hfeas.2.1 hfeas.2.2.1
          hfeas.2.2.2.1 hfeas.2.2.2.2⟩
      · refine ereal_le_coe_of_forall_pos_add fun ε hε => ?_
        let D_ind := expectDist ((Jstar.map (fun s => s.1)).prod (Jstar.map (fun s => s.2.2))) (fun p => d p.1 p.2)
        let D_J := expectDist Jstar (fun t => d t.1 t.2.2)
        let η : ℝ := min (1 / 2) (ε / (|D_ind - D_J| + 1))
        have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
        have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
        let J' := etaMixDist Jstar hη0.le hη1
        obtain ⟨hX, hMC, hac, hIX, hP0⟩ := hfeas
        have hX' : J'.map (fun t => t.1) = P := (etaMixDist_map_X Jstar hη0.le hη1).trans hX
        have hY' : J'.map (fun t => t.2.2) = Jstar.map (fun t => t.2.2) := etaMixDist_map_Y Jstar hη0.le hη1
        have hMC' : IsMarkovChain J' := etaMixDist_isMarkovChain Jstar hMC hη0.le hη1
        have hac' : AbsCont (J'.map (fun t => t.2.2)) P := by rw [hY']; exact hac
        have hIX' : mutualInfo (J'.map (fun t => (t.1, t.2.1))) < R := by
          rw [etaMixDist_mutualInfo_X Jstar hη0.le hη1]
          nlinarith [mutualInfo_nonneg (Jstar.map (fun t => (t.1, t.2.1)))]
        have hKL0 : klDivergence (J'.map (fun t => t.2.2)) P = 0 := by
          rw [hY']
          have hnn1 := klDivergence_nonneg (Jstar.map (fun t => t.2.2)) P hac
          have hnn2 : 0 ≤ max (mutualInfo (Jstar.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 := le_max_right _ _
          linarith
        have hIY_le : mutualInfo (Jstar.map (fun t => (t.2.2, t.2.1))) ≤ R + Rc := by
          have hnn1 := klDivergence_nonneg (Jstar.map (fun t => t.2.2)) P hac
          have : max (mutualInfo (Jstar.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤ 0 := by linarith
          linarith [le_max_left (mutualInfo (Jstar.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0]
        have hIY' : mutualInfo (J'.map (fun t => (t.2.2, t.2.1))) < R + Rc := by
          rw [etaMixDist_mutualInfo_Y Jstar hη0.le hη1]
          nlinarith [mutualInfo_nonneg (Jstar.map (fun t => (t.2.2, t.2.1)))]
        have hach := (dms_rkl_achievability_strict P d hR_pos hRc J' hX' hMC' hac' hIX').2 hKL0 hIY'
        have hD'_le : expectDist J' (fun t => d t.1 t.2.2) ≤ D_J + ε := by
          rw [etaMixDist_expectDist Jstar d hη0.le hη1]
          have hdiff : (1 - η) * D_J + η * D_ind - D_J = η * (D_ind - D_J) := by ring
          have hbound : η * (D_ind - D_J) ≤ ε := by
            calc η * (D_ind - D_J) ≤ η * |D_ind - D_J| := mul_le_mul_of_nonneg_left (le_abs_self _) hη0.le
              _ ≤ (ε / (|D_ind - D_J| + 1)) * (|D_ind - D_J| + 1) :=
                  mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _) (by positivity)
              _ = ε := by field_simp [show |D_ind - D_J| + 1 ≠ 0 by positivity]
          linarith
        calc dmsDStar P d (dmsPerURKL P) R Rc ⊤ hRc 0
            ≤ (expectDist J' (fun t => d t.1 t.2.2) : EReal) := sInf_le ⟨_, rfl, hach⟩
          _ ≤ ((D_J + ε : ℝ) : EReal) := by exact_mod_cast hD'_le
    -- Monotonicity in `Pper`: `dmsDStar ... Pper ≤ dmsDStar ... 0`
    have hmono : dmsDStar P d (dmsPerURKL P) R Rc ⊤ hRc Pper ≤
        dmsDStar P d (dmsPerURKL P) R Rc ⊤ hRc 0 := by
      unfold dmsDStar
      refine sInf_le_sInf ?_
      rintro x ⟨D, rfl, C, hD, hP0⟩
      exact ⟨D, rfl, C, hD, hP0.trans (by exact_mod_cast hP)⟩
    exact hmono.trans hle0
  · -- Converse: `limsup KL ≤ Pper` implies `limsup (1/n) KL ≤ 0`, then apply Theorem 2 converse at `P = 0`
    have hconv0 := thm_dms_rkl_operational_converse P d hR hRc le_rfl hCara
    refine hconv0.trans ?_
    unfold dmsDStar
    refine sInf_le_sInf ?_
    rintro x ⟨D, rfl, C, hD, hP_urkl⟩
    refine ⟨D, rfl, C, hD, ?_⟩
    -- From `limsup dmsPerURKL ≤ Pper`, eventually `dmsPerURKL ≤ Pper + 1`, so `dmsPerRKL ≤ (Pper + 1)/(n+1) → 0`
    have hev := eventually_le_of_limsup_le (by norm_num : (0 : ℝ) < 1) hP_urkl
    have hbound : ∀ᶠ n : ℕ in atTop,
        dmsPerRKL P (n + 1) ((C n).outputDist P hRc) ≤ (((Pper + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
      filter_upwards [hev] with n hn
      unfold dmsPerURKL at hn; unfold dmsPerRKL
      have hac : AbsCont ((C n).outputDist P hRc) (iidDist P (n + 1)) := by
        by_contra hnac; rw [ite_eq_right hnac] at hn
        exact (EReal.coe_lt_top (Pper + 1)).not_ge hn
      rw [ite_eq_left hac] at hn ⊢
      have hkl : klDivergence ((C n).outputDist P hRc) (iidDist P (n + 1)) ≤ Pper + 1 :=
        EReal.coe_le_coe_iff.mp hn
      have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have : (1 / ((n + 1 : ℕ) : ℝ)) * klDivergence ((C n).outputDist P hRc) (iidDist P (n + 1)) ≤
          (Pper + 1) / ((n + 1 : ℕ) : ℝ) := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hkl hm_pos.le
      exact_mod_cast this
    have hlim0 : Tendsto (fun n : ℕ => (((Pper + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) := by
      have h := tendsto_const_nhds (x := Pper + 1) |>.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact ((EReal.continuous_coe_iff.mpr continuous_id).tendsto 0).comp h
    exact (Filter.limsup_le_limsup hbound).trans_eq hlim0.limsup_eq

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
