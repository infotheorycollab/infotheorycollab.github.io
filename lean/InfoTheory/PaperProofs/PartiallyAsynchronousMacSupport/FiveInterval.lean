import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RankOneAndCrossing
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterConverse

/-!
# Five-Interval Product-Law Decomposition (Theorem 2(1) and Theorem 4(2))

Proves the exact five-interval decomposition of `shortJ_S W hd (prodBlockDist p) (prodBlockDist q)`
for temporally independent product laws `P₁ = ⨂ p_k`, `P₂ = ⨂ q_k`:
- For `e₁ ≤ e₂` (`s = e₂ - e₁`):
  `J_S(e₁, e₂) = ∑_{k < m} f_S(p_k, q_{(k + m - s) % m}) - ∑_{k < s} I(X₁; X₂ | Y)_{p_k × q_{m - s + k}}`.
- For `e₂ < e₁` (`s = e₁ - e₂`):
  `J_S(e₁, e₂) = ∑_{k < m} f_S(p_k, q_{(k + s) % m}) - ∑_{m - s ≤ k < m} I(X₁; X₂ | Y)_{p_k × q_{k + s - m}}`.

Immediate corollaries:
1. `five_interval_lower_bound`:
   `shortJ_S W hd (prodBlockDist p) (prodBlockDist q) S e₁ e₂ ≥ ∑_{k < m} f_S(p_k, q_{(k + m + e₁ - e₂) % m}) - |e₁ - e₂| * Δ(W)`.
2. `xor_quarter_product_witness`: for `4 * a ≤ b` and `m = k * b`, `d = k * a`, the guard-band
   product law achieves `J_{s1}(e) = m - 2d ≥ m/2`, `J_{s2}(e) = m`, `J_{s12}(e) = m`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### Coordinatewise Factorization of `shortBlockEffDMC` for Product Laws -/

/-- Effective single-letter channel `W_1(y | x₁) = ∑ x₂, q(x₂) W(y | x₁, x₂)`. -/
def margDMC1 (W : MACChannel X₁ X₂ Y) (q : ProbDist X₂) : DMC X₁ Y where
  trans := fun x₁ y => ∑ x₂ : X₂, q.pmf x₂ * W.trans (x₁, x₂) y
  nonneg := fun x₁ y => Finset.sum_nonneg fun x₂ _ => mul_nonneg (q.nonneg x₂) (W.nonneg (x₁, x₂) y)
  sum_one := fun x₁ => by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, W.sum_one, mul_one]
    exact q.sum_one

/-- Effective single-letter channel `W_2(y | x₂) = ∑ x₁, p(x₁) W(y | x₁, x₂)`. -/
def margDMC2 (W : MACChannel X₁ X₂ Y) (p : ProbDist X₁) : DMC X₂ Y where
  trans := fun x₂ y => ∑ x₁ : X₁, p.pmf x₁ * W.trans (x₁, x₂) y
  nonneg := fun x₂ y => Finset.sum_nonneg fun x₁ _ => mul_nonneg (p.nonneg x₁) (W.nonneg (x₁, x₂) y)
  sum_one := fun x₂ => by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, W.sum_one, mul_one]
    exact p.sum_one

/-- Pure-noise output distribution `Y ~ W(p × q)` (marginal of `W.joint (p.prod q)`). -/
def noiseDist (W : MACChannel X₁ X₂ Y) (p : ProbDist X₁) (q : ProbDist X₂) : ProbDist Y :=
  (W.joint (p.prod q)).snd

lemma margDMC1_joint_eq (W : MACChannel X₁ X₂ Y) (p : ProbDist X₁) (q : ProbDist X₂) :
    (margDMC1 W q).joint p = (W.joint (p.prod q)).map (fun t => (t.1.1, t.2)) := by
  classical
  unfold margDMC1 DMC.joint ProbDist.map ProbDist.prod
  congr; funext ⟨x₁, y⟩; dsimp only
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₁]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte]; ring
    · intro y' _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x₁' _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma margDMC2_joint_eq (W : MACChannel X₁ X₂ Y) (p : ProbDist X₁) (q : ProbDist X₂) :
    (margDMC2 W p).joint q = (W.joint (p.prod q)).map (fun t => (t.1.2, t.2)) := by
  classical
  unfold margDMC2 DMC.joint ProbDist.map ProbDist.prod
  congr; funext ⟨x₂, y⟩; dsimp only
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_eq_single x₂]
  · rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte]; ring
    · intro y' _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x₂' _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-letter transition probability at time `t ∈ Fin (m + d_m)` for `e₁ ≤ e₂` under product laws. -/
def fiveIntervalCoordTrans (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (p : Fin m → ProbDist X₁) (q : Fin m → ProbDist X₂)
    (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) (hle : e₁ ≤ e₂)
    (u₁ : Fin m → X₁) (u₂ : Fin m → X₂) (t : Fin (m + d_m)) (y : Y) : ℝ :=
  if h1 : t.val < e₁ then
    (noiseDist W (p ⟨m - e₁ + t.val, by omega⟩) (q ⟨m - e₂ + t.val, by omega⟩)).pmf y
  else if h2 : t.val < e₂ then
    (margDMC1 W (q ⟨m - e₂ + t.val, by omega⟩)).trans (u₁ ⟨t.val - e₁, by omega⟩) y
  else if h3 : t.val < e₁ + m then
    W.trans (u₁ ⟨t.val - e₁, by omega⟩, u₂ ⟨t.val - e₂, by omega⟩) y
  else if h4 : t.val < e₂ + m then
    (margDMC2 W (p ⟨t.val - e₁ - m, by omega⟩)).trans (u₂ ⟨t.val - e₂, by omega⟩) y
  else
    (noiseDist W (p ⟨t.val - e₁ - m, by omega⟩) (q ⟨t.val - e₂ - m, by omega⟩)).pmf y

/-- Generic coordinatewise marginalization lemma: if `idx : ι → κ` is injective on `S ⊆ ι`,
    averaging `∏ i, if i ∈ S then B i (u (idx i)) else A i` over `u ~ ⨂_k r_k` pushes the
    expectation inside each factor `i ∈ S`. -/
lemma prod_avg_over_subset {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X]
    [DecidableEq ι] [DecidableEq κ]
    (r : κ → ProbDist X) (S : Finset ι) (idx : ι → κ) (hinj : Set.InjOn idx S)
    (A : ι → ℝ) (B : ι → X → ℝ) :
    (∑ u : κ → X, (∏ k : κ, (r k).pmf (u k)) *
      ∏ i : ι, if i ∈ S then B i (u (idx i)) else A i) =
    ∏ i : ι, if i ∈ S then (∑ x : X, (r (idx i)).pmf x * B i x) else A i := by
  classical
  -- Split `∏ i : ι` into `i ∈ S` and `i ∉ S`, pull `∏ i ∉ S, A i` outside the sum
  have hsplit_u : ∀ u : κ → X,
      (∏ i : ι, if i ∈ S then B i (u (idx i)) else A i) =
      (∏ i ∈ Sᶜ, A i) * (∏ i ∈ S, B i (u (idx i))) := fun u => by
    rw [← Finset.prod_mul_prod_compl S, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => by
        rw [Finset.mem_compl] at hi; exact if_neg hi
    · refine Finset.prod_congr rfl fun i hi => if_pos hi
  simp_rw [hsplit_u]
  have hpull : (∑ u : κ → X, (∏ k : κ, (r k).pmf (u k)) * ((∏ i ∈ Sᶜ, A i) * ∏ i ∈ S, B i (u (idx i)))) =
      (∏ i ∈ Sᶜ, A i) * ∑ u : κ → X, (∏ k : κ, (r k).pmf (u k)) * ∏ i ∈ S, B i (u (idx i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  rw [hpull]
  -- Rewrite `∏ i ∈ S, B i (u (idx i))` as `∏ k : κ, g k (u k)` where `g k x = B i x` if `k = idx i` (`i ∈ S`) else `1`!
  let g : κ → X → ℝ := fun k x =>
    if h : ∃ i ∈ S, idx i = k then B (Classical.choose h) x else 1
  have hprod_S : ∀ u : κ → X, (∏ i ∈ S, B i (u (idx i))) = ∏ k : κ, g k (u k) := fun u => by
    rw [← Finset.prod_mul_prod_compl (S.image idx)]
    have hcompl : ∏ k ∈ (S.image idx)ᶜ, g k (u k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      rw [Finset.mem_compl, Finset.mem_image] at hk
      simp [g, hk]
    rw [hcompl, mul_one, Finset.prod_image (fun a ha b hb h => hinj ha hb h)]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hex : ∃ i' ∈ S, idx i' = idx i := ⟨i, hi, rfl⟩
    have hch : Classical.choose hex = i :=
      hinj (Classical.choose_spec hex).1 hi (Classical.choose_spec hex).2
    simp [g, hex, hch]
  simp_rw [hprod_S, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k x => (r k).pmf x * g k x)]
  -- Evaluate `∏ k : κ, ∑ x, r k x * g k x`
  rw [← Finset.prod_mul_prod_compl (S.image idx)]
  have hcompl2 : ∏ k ∈ (S.image idx)ᶜ, ∑ x : X, (r k).pmf x * g k x = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    rw [Finset.mem_compl, Finset.mem_image] at hk
    simp [g, hk, (r k).sum_one]
  rw [hcompl2, mul_one, Finset.prod_image (fun a ha b hb h => hinj ha hb h)]
  have hS_eq : ∏ i ∈ S, ∑ x : X, (r (idx i)).pmf x * g (idx i) x =
      ∏ i ∈ S, ∑ x : X, (r (idx i)).pmf x * B i x := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hex : ∃ i' ∈ S, idx i' = idx i := ⟨i, hi, rfl⟩
    have hch : Classical.choose hex = i :=
      hinj (Classical.choose_spec hex).1 hi (Classical.choose_spec hex).2
    simp [g, hex, hch]
  rw [hS_eq]
  -- Recombine `∏ i ∈ Sᶜ, A i` and `∏ i ∈ S, ...`
  rw [← Finset.prod_mul_prod_compl S]
  rw [mul_comm (∏ i ∈ Sᶜ, A i)]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => (if_pos hi).symm
  · refine Finset.prod_congr rfl fun i hi => by
      rw [Finset.mem_compl] at hi; exact (if_neg hi).symm

/-- Key factorization lemma: for product laws `P₁ = prodBlockDist p` and `P₂ = prodBlockDist q`
    and `e₁ ≤ e₂`, `shortBlockEffDMC` factors coordinatewise across `t : Fin (m + d_m)`! -/
lemma shortBlockEffDMC_prod_eq (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (p : Fin m → ProbDist X₁) (q : Fin m → ProbDist X₂)
    (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) (hle : e₁ ≤ e₂)
    (u₁ : Fin m → X₁) (u₂ : Fin m → X₂) (z : Fin (m + d_m) → Y) :
    (shortBlockEffDMC W hd (prodBlockDist p) (prodBlockDist q) e₁ e₂ he₁ he₂).trans (u₁, u₂) z =
      ∏ t : Fin (m + d_m), fiveIntervalCoordTrans W hd p q e₁ e₂ he₁ he₂ hle u₁ u₂ t (z t) := by
  classical
  unfold shortBlockEffDMC prodBlockDist DMC.power
  dsimp only
  -- Apply `prod_avg_over_subset` four times: `u₂n`, `u₂p`, `u₁n`, `u₁p`!
  let S2n : Finset (Fin (m + d_m)) := Finset.univ.filter (fun t => e₂ + m ≤ t.val)
  let S2p : Finset (Fin (m + d_m)) := Finset.univ.filter (fun t => t.val < e₂)
  let S1n : Finset (Fin (m + d_m)) := Finset.univ.filter (fun t => e₁ + m ≤ t.val)
  let S1p : Finset (Fin (m + d_m)) := Finset.univ.filter (fun t => t.val < e₁)
  let idx2n : Fin (m + d_m) → Fin m := fun t => ⟨if e₂ + m ≤ t.val then t.val - e₂ - m else 0, by split_ifs <;> omega⟩
  let idx2p : Fin (m + d_m) → Fin m := fun t => ⟨if t.val < e₂ then m - e₂ + t.val else 0, by split_ifs <;> omega⟩
  let idx1n : Fin (m + d_m) → Fin m := fun t => ⟨if e₁ + m ≤ t.val then t.val - e₁ - m else 0, by split_ifs <;> omega⟩
  let idx1p : Fin (m + d_m) → Fin m := fun t => ⟨if t.val < e₁ then m - e₁ + t.val else 0, by split_ifs <;> omega⟩
  have hinj2n : Set.InjOn idx2n S2n := fun a ha b hb h => by
    simp only [S2n, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hv := congrArg Fin.val h; dsimp only [idx2n] at hv; rw [if_pos ha, if_pos hb] at hv
    exact Fin.ext (by omega)
  have hinj2p : Set.InjOn idx2p S2p := fun a ha b hb h => by
    simp only [S2p, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hv := congrArg Fin.val h; dsimp only [idx2p] at hv; rw [if_pos ha, if_pos hb] at hv
    exact Fin.ext (by omega)
  have hinj1n : Set.InjOn idx1n S1n := fun a ha b hb h => by
    simp only [S1n, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hv := congrArg Fin.val h; dsimp only [idx1n] at hv; rw [if_pos ha, if_pos hb] at hv
    exact Fin.ext (by omega)
  have hinj1p : Set.InjOn idx1p S1p := fun a ha b hb h => by
    simp only [S1p, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hv := congrArg Fin.val h; dsimp only [idx1p] at hv; rw [if_pos ha, if_pos hb] at hv
    exact Fin.ext (by omega)
  -- Step 1: pull out `u₂n`
  have h1 : ∀ u₁p u₁n u₂p,
      (∑ u₂n : Fin m → X₂, (∏ j, (q j).pmf (u₂n j)) *
        ∏ t : Fin (m + d_m), W.trans
          (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, shortShiftedSym hd u₂p u₂ u₂n e₂ he₂ t) (z t)) =
      ∏ t : Fin (m + d_m),
        if ht2n : t ∈ S2n then
          ∑ x₂ : X₂, (q (idx2n t)).pmf x₂ * W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
        else
          W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t,
            if h : t.val < e₂ then u₂p ⟨m - e₂ + t.val, by omega⟩
            else u₂ ⟨t.val - e₂, by
              have : ¬ e₂ + m ≤ t.val := by simpa [S2n] using ht2n
              omega⟩) (z t) := by
    intro u₁p u₁n u₂p
    let A2n : Fin (m + d_m) → ℝ := fun t =>
      W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t,
        if h : t.val < e₂ then u₂p ⟨m - e₂ + t.val, by omega⟩
        else if h2 : t.val < e₂ + m then u₂ ⟨t.val - e₂, by omega⟩
        else u₂ ⟨0, by omega⟩) (z t)
    let B2n : Fin (m + d_m) → X₂ → ℝ := fun t x₂ =>
      W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
    have hrew : ∀ u₂n : Fin m → X₂,
        (∏ t : Fin (m + d_m), W.trans
          (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, shortShiftedSym hd u₂p u₂ u₂n e₂ he₂ t) (z t)) =
        ∏ t : Fin (m + d_m),
          if t ∈ S2n then B2n t (u₂n (idx2n t)) else A2n t := fun u₂n => by
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases ht : t ∈ S2n
      · rw [if_pos ht]; dsimp only [B2n]
        simp only [S2n, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        congr 1; congr 1; unfold shortShiftedSym
        rw [dif_neg (by omega), dif_neg (by omega)]
        congr 1; apply Fin.ext; dsimp only [idx2n]; rw [if_pos ht]
      · rw [if_neg ht]; dsimp only [A2n]
        simp only [S2n, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
        congr 1; congr 1; unfold shortShiftedSym
        by_cases h1 : t.val < e₂ <;> simp [h1, ht]
    simp_rw [hrew]
    rw [prod_avg_over_subset q S2n idx2n hinj2n A2n B2n]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht : t ∈ S2n
    · rw [if_pos ht, dif_pos ht]
    · rw [if_neg ht, dif_neg ht]; dsimp only [A2n]
      simp only [S2n, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
      by_cases h1 : t.val < e₂ <;> simp [h1, ht]
  -- Step 2: pull out `u₂p`, `u₁n`, `u₁p` in the exact same way!
  -- Actually let's apply `prod_avg_over_subset` sequentially after rewriting `mul_assoc`!
  have hmul4 : ∀ (a b c d : ℝ), a * b * c * d = a * (b * (c * d)) := fun _ _ _ _ => by ring
  -- Rewrite the 4-fold sum as nested `∑ u₁p, P₁ * ∑ u₁n, P₁ * ∑ u₂p, P₂ * ∑ u₂n, P₂ * ∏ t`
  have hnest :
      (∑ u₁p, ∑ u₁n, ∑ u₂p, ∑ u₂n,
        (∏ j, (p j).pmf (u₁p j)) * (∏ j, (p j).pmf (u₁n j)) *
        (∏ j, (q j).pmf (u₂p j)) * (∏ j, (q j).pmf (u₂n j)) *
        ∏ t, W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, shortShiftedSym hd u₂p u₂ u₂n e₂ he₂ t) (z t)) =
      ∑ u₁p, (∏ j, (p j).pmf (u₁p j)) *
        ∑ u₁n, (∏ j, (p j).pmf (u₁n j)) *
          ∑ u₂p, (∏ j, (q j).pmf (u₂p j)) *
            ∑ u₂n, (∏ j, (q j).pmf (u₂n j)) *
              ∏ t, W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, shortShiftedSym hd u₂p u₂ u₂n e₂ he₂ t) (z t) := by
    refine Finset.sum_congr rfl fun u₁p _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₁n _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u₂p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u₂n _ => by ring
  rw [hnest]
  simp_rw [h1]
  -- Step 2: pull out `u₂p`
  have h2 : ∀ u₁p u₁n,
      (∑ u₂p : Fin m → X₂, (∏ j, (q j).pmf (u₂p j)) *
        ∏ t : Fin (m + d_m),
          if ht2n : t ∈ S2n then
            ∑ x₂ : X₂, (q (idx2n t)).pmf x₂ * W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
          else
            W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t,
              if h : t.val < e₂ then u₂p ⟨m - e₂ + t.val, by omega⟩
              else u₂ ⟨t.val - e₂, by have : ¬ e₂ + m ≤ t.val := (by simpa [S2n] using ht2n); omega⟩) (z t)) =
      ∏ t : Fin (m + d_m),
        if h2p : t.val < e₂ then
          ∑ x₂ : X₂, (q ⟨m - e₂ + t.val, by omega⟩).pmf x₂ * W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
        else if h2n : e₂ + m ≤ t.val then
          ∑ x₂ : X₂, (q ⟨t.val - e₂ - m, by omega⟩).pmf x₂ * W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
        else
          W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, u₂ ⟨t.val - e₂, by omega⟩) (z t) := by
    intro u₁p u₁n
    let A2p : Fin (m + d_m) → ℝ := fun t =>
      if h2n : e₂ + m ≤ t.val then
        ∑ x₂ : X₂, (q ⟨t.val - e₂ - m, by omega⟩).pmf x₂ * W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
      else if hlt : t.val < e₂ + m then
        W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, u₂ ⟨t.val - e₂, by omega⟩) (z t)
      else 0
    let B2p : Fin (m + d_m) → X₂ → ℝ := fun t x₂ =>
      W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
    have hrew : ∀ u₂p : Fin m → X₂,
        (∏ t : Fin (m + d_m),
          if ht2n : t ∈ S2n then
            ∑ x₂ : X₂, (q (idx2n t)).pmf x₂ * W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
          else
            W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t,
              if h : t.val < e₂ then u₂p ⟨m - e₂ + t.val, by omega⟩
              else u₂ ⟨t.val - e₂, by have : ¬ e₂ + m ≤ t.val := (by simpa [S2n] using ht2n); omega⟩) (z t)) =
        ∏ t : Fin (m + d_m),
          if t ∈ S2p then B2p t (u₂p (idx2p t)) else A2p t := fun u₂p => by
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases ht2p : t ∈ S2p
      · have hlt : t.val < e₂ := (Finset.mem_filter.mp ht2p).2
        have hnot2n : t ∉ S2n := by simp only [S2n, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [dif_neg hnot2n, dif_pos hlt, if_pos ht2p]
        dsimp only [B2p]
        have hidx : idx2p t = ⟨m - e₂ + t.val, by omega⟩ := Fin.ext (by dsimp [idx2p]; rw [if_pos hlt])
        rw [hidx]
      · rw [if_neg ht2p]; dsimp only [A2p]
        have hge : ¬ t.val < e₂ := by simpa [S2p] using ht2p
        by_cases h2n : e₂ + m ≤ t.val
        · have ht2n : t ∈ S2n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2n⟩
          rw [dif_pos ht2n, dif_pos h2n]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          have hidx : idx2n t = ⟨t.val - e₂ - m, by omega⟩ := Fin.ext (by dsimp [idx2n]; rw [if_pos h2n])
          rw [hidx]
        · have ht2n : t ∉ S2n := by simp [S2n, h2n]
          rw [dif_neg ht2n, dif_neg hge, dif_neg h2n, dif_pos (by omega)]
    simp_rw [hrew]
    rw [prod_avg_over_subset q S2p idx2p hinj2p A2p B2p]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases hlt : t.val < e₂
    · have ht2p : t ∈ S2p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [if_pos ht2p, dif_pos hlt]
      dsimp only [B2p]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      have hidx : idx2p t = ⟨m - e₂ + t.val, by omega⟩ := Fin.ext (by dsimp [idx2p]; rw [if_pos hlt])
      rw [hidx]
    · have ht2p : t ∉ S2p := by simp [S2p, hlt]
      rw [if_neg ht2p, dif_neg hlt]; dsimp only [A2p]
      by_cases h2n : e₂ + m ≤ t.val
      · rw [dif_pos h2n, dif_pos h2n]
      · rw [dif_neg h2n, dif_neg h2n, dif_pos (by omega)]
  simp_rw [h2]
  -- Step 3: pull out `u₁n`
  have h3 : ∀ u₁p,
      (∑ u₁n : Fin m → X₁, (∏ j, (p j).pmf (u₁n j)) *
        ∏ t : Fin (m + d_m),
          if h2p : t.val < e₂ then
            ∑ x₂ : X₂, (q ⟨m - e₂ + t.val, by omega⟩).pmf x₂ * W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
          else if h2n : e₂ + m ≤ t.val then
            ∑ x₂ : X₂, (q ⟨t.val - e₂ - m, by omega⟩).pmf x₂ * W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
          else
            W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, u₂ ⟨t.val - e₂, by omega⟩) (z t)) =
      ∏ t : Fin (m + d_m),
        if h1p : t.val < e₁ then
          ∑ x₂ : X₂, (q ⟨m - e₂ + t.val, by omega⟩).pmf x₂ * W.trans (u₁p ⟨m - e₁ + t.val, by omega⟩, x₂) (z t)
        else if h2p : t.val < e₂ then
          (margDMC1 W (q ⟨m - e₂ + t.val, by omega⟩)).trans (u₁ ⟨t.val - e₁, by omega⟩) (z t)
        else if h1n : t.val < e₁ + m then
          W.trans (u₁ ⟨t.val - e₁, by omega⟩, u₂ ⟨t.val - e₂, by omega⟩) (z t)
        else if h2n : t.val < e₂ + m then
          (margDMC2 W (p ⟨t.val - e₁ - m, by omega⟩)).trans (u₂ ⟨t.val - e₂, by omega⟩) (z t)
        else
          (noiseDist W (p ⟨t.val - e₁ - m, by omega⟩) (q ⟨t.val - e₂ - m, by omega⟩)).pmf (z t) := by
    intro u₁p
    let B1n : Fin (m + d_m) → X₁ → ℝ := fun t x₁ =>
      if h2n : e₂ + m ≤ t.val then
        ∑ x₂ : X₂, (q ⟨t.val - e₂ - m, by omega⟩).pmf x₂ * W.trans (x₁, x₂) (z t)
      else if hlt : e₂ ≤ t.val ∧ t.val < e₂ + m then
        W.trans (x₁, u₂ ⟨t.val - e₂, by omega⟩) (z t)
      else 0
    let A1n : Fin (m + d_m) → ℝ := fun t =>
      if h1p : t.val < e₁ then
        ∑ x₂ : X₂, (q ⟨m - e₂ + t.val, by omega⟩).pmf x₂ * W.trans (u₁p ⟨m - e₁ + t.val, by omega⟩, x₂) (z t)
      else if h2p : t.val < e₂ then
        (margDMC1 W (q ⟨m - e₂ + t.val, by omega⟩)).trans (u₁ ⟨t.val - e₁, by omega⟩) (z t)
      else if h1n : t.val < e₁ + m then
        W.trans (u₁ ⟨t.val - e₁, by omega⟩, u₂ ⟨t.val - e₂, by omega⟩) (z t)
      else 0
    have hrew : ∀ u₁n : Fin m → X₁,
        (∏ t : Fin (m + d_m),
          if h2p : t.val < e₂ then
            ∑ x₂ : X₂, (q ⟨m - e₂ + t.val, by omega⟩).pmf x₂ * W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
          else if h2n : e₂ + m ≤ t.val then
            ∑ x₂ : X₂, (q ⟨t.val - e₂ - m, by omega⟩).pmf x₂ * W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, x₂) (z t)
          else
            W.trans (shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t, u₂ ⟨t.val - e₂, by omega⟩) (z t)) =
        ∏ t : Fin (m + d_m), if t ∈ S1n then B1n t (u₁n (idx1n t)) else A1n t := fun u₁n => by
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases ht1n : t ∈ S1n
      · have hge1 : e₁ + m ≤ t.val := (Finset.mem_filter.mp ht1n).2
        have hnot2p : ¬ t.val < e₂ := by omega
        have hsh : shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t = u₁n (idx1n t) := by
          unfold shortShiftedSym; rw [dif_neg (by omega), dif_neg (by omega)]
          congr 1; apply Fin.ext; dsimp only [idx1n]; rw [if_pos hge1]
        rw [if_pos ht1n, dif_neg hnot2p, hsh]
        dsimp only [B1n]
        by_cases h2n : e₂ + m ≤ t.val
        · rw [dif_pos h2n, dif_pos h2n]
        · rw [dif_neg h2n, dif_neg h2n, dif_pos (by omega)]
      · have hlt1 : t.val < e₁ + m := by
          have := mt (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩) ht1n; omega
        rw [if_neg ht1n]
        dsimp only [A1n]
        by_cases h1p : t.val < e₁
        · have h2p : t.val < e₂ := by omega
          have hsh : shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t = u₁p ⟨m - e₁ + t.val, by omega⟩ := by
            unfold shortShiftedSym; rw [dif_pos h1p]
          rw [dif_pos h2p, dif_pos h1p, hsh]
        · rw [dif_neg h1p]
          have hsh : shortShiftedSym hd u₁p u₁ u₁n e₁ he₁ t = u₁ ⟨t.val - e₁, by omega⟩ := by
            unfold shortShiftedSym; rw [dif_neg h1p, dif_pos hlt1]
          by_cases h2p : t.val < e₂
          · rw [dif_pos h2p, dif_pos h2p, hsh]; rfl
          · have hnot2n : ¬ e₂ + m ≤ t.val := by omega
            rw [dif_neg h2p, dif_neg hnot2n, dif_neg h2p, dif_pos hlt1, hsh]
    simp_rw [hrew]
    rw [prod_avg_over_subset p S1n idx1n hinj1n A1n B1n]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht1n : t ∈ S1n
    · have hge1 : e₁ + m ≤ t.val := (Finset.mem_filter.mp ht1n).2
      rw [if_pos ht1n, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      dsimp only [B1n]
      by_cases h2n : t.val < e₂ + m
      · rw [dif_pos h2n]
        have hnot : ¬ e₂ + m ≤ t.val := by omega
        simp_rw [dif_neg hnot, dif_pos (show e₂ ≤ t.val ∧ t.val < e₂ + m by omega)]
        unfold margDMC2; dsimp only
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        have hidx : idx1n t = ⟨t.val - e₁ - m, by omega⟩ := Fin.ext (by dsimp [idx1n]; rw [if_pos hge1])
        rw [hidx]
      · rw [dif_neg h2n]
        have hge2 : e₂ + m ≤ t.val := by omega
        simp_rw [dif_pos hge2]
        unfold noiseDist ProbDist.snd DMC.joint ProbDist.prod; dsimp only
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        have hidx : idx1n t = ⟨t.val - e₁ - m, by omega⟩ := Fin.ext (by dsimp [idx1n]; rw [if_pos hge1])
        rw [hidx]; ring
    · have hlt1 : t.val < e₁ + m := by
        have := mt (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩) ht1n; omega
      rw [if_neg ht1n]; dsimp only [A1n]
      by_cases h1p : t.val < e₁
      · rw [dif_pos h1p, dif_pos h1p]
      · rw [dif_neg h1p, dif_neg h1p]
        by_cases h2p : t.val < e₂
        · rw [dif_pos h2p, dif_pos h2p]
        · rw [dif_neg h2p, dif_neg h2p, dif_pos hlt1, dif_pos hlt1]
  simp_rw [h3]
  -- Step 4: pull out `u₁p`
  let B1p : Fin (m + d_m) → X₁ → ℝ := fun t x₁ =>
    if h2p : t.val < e₂ then
      ∑ x₂ : X₂, (q ⟨m - e₂ + t.val, by omega⟩).pmf x₂ * W.trans (x₁, x₂) (z t)
    else 0
  let A1p : Fin (m + d_m) → ℝ := fun t =>
    fiveIntervalCoordTrans W hd p q e₁ e₂ he₁ he₂ hle u₁ u₂ t (z t)
  have hrew4 : ∀ u₁p : Fin m → X₁,
      (∏ t : Fin (m + d_m),
        if h1p : t.val < e₁ then
          ∑ x₂ : X₂, (q ⟨m - e₂ + t.val, by omega⟩).pmf x₂ * W.trans (u₁p ⟨m - e₁ + t.val, by omega⟩, x₂) (z t)
        else if h2p : t.val < e₂ then
          (margDMC1 W (q ⟨m - e₂ + t.val, by omega⟩)).trans (u₁ ⟨t.val - e₁, by omega⟩) (z t)
        else if h1n : t.val < e₁ + m then
          W.trans (u₁ ⟨t.val - e₁, by omega⟩, u₂ ⟨t.val - e₂, by omega⟩) (z t)
        else if h2n : t.val < e₂ + m then
          (margDMC2 W (p ⟨t.val - e₁ - m, by omega⟩)).trans (u₂ ⟨t.val - e₂, by omega⟩) (z t)
        else
          (noiseDist W (p ⟨t.val - e₁ - m, by omega⟩) (q ⟨t.val - e₂ - m, by omega⟩)).pmf (z t)) =
      ∏ t : Fin (m + d_m), if t ∈ S1p then B1p t (u₁p (idx1p t)) else A1p t := fun u₁p => by
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht1p : t ∈ S1p
    · have hlt1 : t.val < e₁ := (Finset.mem_filter.mp ht1p).2
      rw [if_pos ht1p, dif_pos hlt1]
      dsimp only [B1p]; rw [dif_pos (by omega)]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      have hidx : idx1p t = ⟨m - e₁ + t.val, by omega⟩ := Fin.ext (by dsimp [idx1p]; rw [if_pos hlt1])
      rw [hidx]
    · have hge1 : ¬ t.val < e₁ := by simpa [S1p] using ht1p
      rw [if_neg ht1p, dif_neg hge1]
      dsimp only [A1p, fiveIntervalCoordTrans]; rw [dif_neg hge1]
  simp_rw [hrew4]
  rw [prod_avg_over_subset p S1p idx1p hinj1p A1p B1p]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht1p : t ∈ S1p
  · have hlt1 : t.val < e₁ := (Finset.mem_filter.mp ht1p).2
    rw [if_pos ht1p]
    dsimp only [B1p, fiveIntervalCoordTrans]
    rw [dif_pos hlt1]
    simp_rw [dif_pos (show t.val < e₂ by omega)]
    unfold noiseDist ProbDist.snd DMC.joint ProbDist.prod; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    have hidx : idx1p t = ⟨m - e₁ + t.val, by omega⟩ := Fin.ext (by dsimp [idx1p]; rw [if_pos hlt1])
    rw [hidx]; ring
  · rw [if_neg ht1p]

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
