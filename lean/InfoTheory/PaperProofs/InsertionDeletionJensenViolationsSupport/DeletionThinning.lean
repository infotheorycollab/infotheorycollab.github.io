import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.UniversalIdentity
import InfoTheory.PaperProofs.InsertionDeletionZeroEdge

/-!
# Lemma 3 & Theorem 5(2): Deletion-Vertex Thinning `(TD)` and Radial Limit `L(u)`

Proves Lemma 3 (`lem:TD`) and the full reduction of Theorem 5(2) (`thm:zero-edge`):
* `TD_holds`: `InfoTheory.PaperProofs.InsertionDeletionZeroEdge.TD`, i.e.,
  `C_IDS(λ p + (1 - λ)(1, 0)) ≤ λ C_IDS(p)` unconditionally on `Δ`.
* `edgeChords_iff_TI`: global zero-edge chord convexity is equivalent to `(TI)` alone.
* `radialCap_div_monotone`: `ρ ↦ C(ρ, u) / ρ` is nondecreasing on `(0, 1]`.
* `radialCap_le_mul`: `C(ρ, u) ≤ ρ * C(1, u)` for `ρ ∈ (0, 1]`.
* `radialLimit_tendsto`: `L(u) := lim_{ρ ↓ 0} C(ρ, u) / ρ = inf_{0 < ρ ≤ 1} C(ρ, u) / ρ`.
-/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel
open InfoTheory.PaperProofs.InsertionDeletionZeroEdge

/-! ### Survivor-mask subsequence and exact channel factorization -/

/-- Filter a list of bits by a boolean survivor mask (same length). -/
def maskSubseqList : List Bool → List Bool → List Bool
  | x :: xs, true :: ms => x :: maskSubseqList xs ms
  | _ :: xs, false :: ms => maskSubseqList xs ms
  | _, _ => []

/-- Number of `true` entries in a mask `m : Fin n → Bool`. -/
def maskCount {n : ℕ} (m : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => m i = true)).card

lemma maskCount_le {n : ℕ} (m : Fin n → Bool) : maskCount m ≤ n := by
  unfold maskCount
  calc (Finset.univ.filter (fun i : Fin n => m i = true)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma maskSubseqList_length {n : ℕ} (x m : Fin n → Bool) :
    (maskSubseqList (List.ofFn x) (List.ofFn m)).length = maskCount m := by
  induction n with
  | zero => simp [maskSubseqList, maskCount]
  | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ]
      have hcard : maskCount m = (if m 0 = true then 1 else 0) + maskCount (fun i : Fin n => m i.succ) := by
        unfold maskCount
        have hsum : ∀ {k : ℕ} (f : Fin k → Bool),
            (Finset.univ.filter (fun i : Fin k => f i = true)).card =
              ∑ i : Fin k, if f i = true then 1 else 0 := by
          intro k f; simp [Finset.sum_ite]
        rw [hsum, hsum, Fin.sum_univ_succ]
      rw [hcard]
      cases hm0 : m 0
      · simp only [maskSubseqList, Bool.false_eq_true, ite_false, zero_add]
        exact ih (fun i => x i.succ) (fun i => m i.succ)
      · simp only [maskSubseqList, List.length_cons, ite_true]
        rw [ih (fun i => x i.succ) (fun i => m i.succ)]
        omega

/-- Extract the survivor subsequence as a function `Fin (maskCount m) → Bool`. -/
def maskSubseq {n : ℕ} (m : Fin n → Bool) (x : Fin n → Bool) : Fin (maskCount m) → Bool :=
  fun i => (maskSubseqList (List.ofFn x) (List.ofFn m)).get ⟨i.1, by
    rw [maskSubseqList_length]; exact i.2⟩

lemma maskSubseq_toList {n : ℕ} (m x : Fin n → Bool) :
    List.ofFn (maskSubseq m x) = maskSubseqList (List.ofFn x) (List.ofFn m) := by
  apply List.ext_getElem
  · simp [maskSubseqList_length]
  · intro i h1 h2; simp [maskSubseq]

/-- Single-bit Bernoulli survivor-mask weight. -/
def maskProb1 (lam : ℝ) (b : Bool) : ℝ :=
  if b then lam else 1 - lam

lemma maskProb1_nonneg {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (b : Bool) :
    0 ≤ maskProb1 lam b := by
  cases b <;> simp [maskProb1] <;> linarith

lemma maskProb1_sum_one (lam : ℝ) : ∑ b : Bool, maskProb1 lam b = 1 := by
  simp [maskProb1]

/-- Exact thinning identity for `idsProb`:
    `IDS(λ p_d + (1 - λ), λ p_i)` equals pre-deleting with i.i.d. `Bern(λ)` survivor mask `M`
    followed by `IDS(p_d, p_i)`. -/
theorem idsProb_thin_eq_sum_mask (pd pi lam : ℝ) :
    ∀ (n : ℕ) (x : Fin n → Bool) (y : List Bool),
      idsProb (lam * pd + (1 - lam)) (lam * pi) (List.ofFn x) y =
        ∑ m : Fin n → Bool, (∏ i : Fin n, maskProb1 lam (m i)) *
          idsProb pd pi (maskSubseqList (List.ofFn x) (List.ofFn m)) y
  | 0, x, y => by
      simp only [List.ofFn_zero, Finset.univ_unique, Finset.sum_singleton, Finset.prod_empty,
        one_mul, maskSubseqList]
      cases y <;> simp [idsProb]
  | n + 1, x, y => by
      let x0 := x 0
      let xs : Fin n → Bool := fun i => x i.succ
      have hx : List.ofFn x = x0 :: List.ofFn xs := List.ofFn_succ
      let mEquiv : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
      rw [← mEquiv.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (m0 : Bool) (ms : Fin n → Bool),
          (∏ i : Fin (n + 1), maskProb1 lam (mEquiv (m0, ms) i)) *
            idsProb pd pi (maskSubseqList (List.ofFn x) (List.ofFn (mEquiv (m0, ms)))) y =
          maskProb1 lam m0 * ((∏ i : Fin n, maskProb1 lam (ms i)) *
            idsProb pd pi (maskSubseqList (x0 :: List.ofFn xs) (m0 :: List.ofFn ms)) y) := by
        intro m0 ms
        have hprod : (∏ i : Fin (n + 1), maskProb1 lam (mEquiv (m0, ms) i)) =
            maskProb1 lam m0 * ∏ i : Fin n, maskProb1 lam (ms i) := by
          rw [Fin.prod_univ_succ]; rfl
        have hmList : List.ofFn (mEquiv (m0, ms)) = m0 :: List.ofFn ms := by
          rw [List.ofFn_succ]; rfl
        rw [hprod, hx, hmList, mul_assoc]
      simp_rw [hterm]
      rw [Fintype.sum_bool]
      have hmT : maskProb1 lam true = lam := rfl
      have hmF : maskProb1 lam false = 1 - lam := rfl
      simp only [hmT, hmF, maskSubseqList]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [← idsProb_thin_eq_sum_mask pd pi lam n xs y]
      have hq : 1 - (lam * pd + (1 - lam)) - lam * pi = lam * (1 - pd - pi) := by ring
      rw [hx]
      match y with
      | [] =>
          simp only [idsProb]
          have hT : (∑ ms : Fin n → Bool, (∏ i : Fin n, maskProb1 lam (ms i)) *
              (pd * idsProb pd pi (maskSubseqList (List.ofFn xs) (List.ofFn ms)) [])) =
              pd * idsProb (lam * pd + (1 - lam)) (lam * pi) (List.ofFn xs) [] := by
            rw [idsProb_thin_eq_sum_mask pd pi lam n xs [], Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ms _ => by ring)
          rw [hT]; ring
      | [b] =>
          simp only [idsProb, hq]
          have hT : (∑ ms : Fin n → Bool, (∏ i : Fin n, maskProb1 lam (ms i)) *
              (pd * idsProb pd pi (maskSubseqList (List.ofFn xs) (List.ofFn ms)) [b] +
                if x0 = b then (1 - pd - pi) * idsProb pd pi (maskSubseqList (List.ofFn xs) (List.ofFn ms)) [] else 0)) =
              pd * idsProb (lam * pd + (1 - lam)) (lam * pi) (List.ofFn xs) [b] +
                if x0 = b then (1 - pd - pi) * idsProb (lam * pd + (1 - lam)) (lam * pi) (List.ofFn xs) [] else 0 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [idsProb_thin_eq_sum_mask pd pi lam n xs [b], Finset.mul_sum]
              refine Finset.sum_congr rfl (fun ms _ => by ring)
            · by_cases hxb : x0 = b
              · simp only [hxb, ite_true]
                rw [idsProb_thin_eq_sum_mask pd pi lam n xs [], Finset.mul_sum]
                refine Finset.sum_congr rfl (fun ms _ => by ring)
              · simp [hxb]
          rw [hT]
          by_cases hxb : x0 = b <;> simp [hxb] <;> ring
      | b₁ :: b₂ :: ys =>
          simp only [idsProb, hq]
          have hT : (∑ ms : Fin n → Bool, (∏ i : Fin n, maskProb1 lam (ms i)) *
              (pd * idsProb pd pi (maskSubseqList (List.ofFn xs) (List.ofFn ms)) (b₁ :: b₂ :: ys) +
                (if x0 = b₁ then (1 - pd - pi) * idsProb pd pi (maskSubseqList (List.ofFn xs) (List.ofFn ms)) (b₂ :: ys) else 0) +
                (pi / 4) * idsProb pd pi (maskSubseqList (List.ofFn xs) (List.ofFn ms)) ys)) =
              pd * idsProb (lam * pd + (1 - lam)) (lam * pi) (List.ofFn xs) (b₁ :: b₂ :: ys) +
                (if x0 = b₁ then (1 - pd - pi) * idsProb (lam * pd + (1 - lam)) (lam * pi) (List.ofFn xs) (b₂ :: ys) else 0) +
                (pi / 4) * idsProb (lam * pd + (1 - lam)) (lam * pi) (List.ofFn xs) ys := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · congr 1
              · rw [idsProb_thin_eq_sum_mask pd pi lam n xs (b₁ :: b₂ :: ys), Finset.mul_sum]
                refine Finset.sum_congr rfl (fun ms _ => by ring)
              · by_cases hxb : x0 = b₁
                · simp only [hxb, ite_true]
                  rw [idsProb_thin_eq_sum_mask pd pi lam n xs (b₂ :: ys), Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun ms _ => by ring)
                · simp [hxb]
            · rw [idsProb_thin_eq_sum_mask pd pi lam n xs ys, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun ms _ => by ring)
          rw [hT]
          by_cases hxb : x0 = b₁ <;> simp [hxb] <;> ring

/-! ### Survivor-mask genie bound `I(X^n; Y) ≤ E[J_J(p)]` -/

/-- Embedding `OutType k ↪ OutType n` when `k ≤ n`. -/
def liftOut {k n : ℕ} (h : k ≤ n) (y : OutType k) : OutType n :=
  ⟨⟨y.1.1, by omega⟩, y.2⟩

lemma liftOut_injective {k n : ℕ} (h : k ≤ n) : Function.Injective (liftOut h) := by
  intro y₁ y₂ heq
  apply outType_ext
  have := congrArg (fun z : OutType n => List.ofFn z.2) heq
  simpa [liftOut] using this

lemma idsProb_eq_zero_of_length_gt {pd pi : ℝ} (x y : List Bool) (h : 2 * x.length < y.length) :
    idsProb pd pi x y = 0 := by
  have hx : x = List.ofFn (fun i : Fin x.length => x.get i) := by
    apply List.ext_getElem <;> simp
  rw [hx, idsProb_eq_sum_edit_repl]
  refine Finset.sum_eq_zero (fun e _ => ?_)
  have : (∑ r : Fin x.length → Bool × Bool, ((1 : ℝ) / 4) ^ x.length *
      (if idsOutList (List.ofFn (fun i : Fin x.length => x.get i)) (List.ofFn e) (List.ofFn r) = y
        then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun r _ => ?_)
    have hne : idsOutList (List.ofFn (fun i : Fin x.length => x.get i)) (List.ofFn e) (List.ofFn r) ≠ y := by
      intro heq
      have hlen := idsOutList_length_le (List.ofFn (fun i : Fin x.length => x.get i)) (List.ofFn e) (List.ofFn r)
      rw [heq, List.length_ofFn] at hlen
      omega
    rw [if_neg hne, mul_zero]
  rw [this, mul_zero]

private lemma shannonEntropy_channel_chain {U V : Type*} [Fintype U] [Fintype V]
    (PU : ProbDist U) (K : U → ProbDist V) (R : ProbDist (U × V))
    (hR : ∀ u v, R.pmf (u, v) = PU.pmf u * (K u).pmf v) :
    shannonEntropy R = shannonEntropy PU + ∑ u : U, PU.pmf u * shannonEntropy (K u) := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  have hrow : ∀ u : U,
      (∑ v : V, negPLogP (R.pmf (u, v))) =
        negPLogP (PU.pmf u) + PU.pmf u * ∑ v : V, negPLogP ((K u).pmf v) := by
    intro u
    by_cases hpu : PU.pmf u = 0
    · simp [hR, hpu, negPLogP_zero]
    · have hpu_pos : 0 < PU.pmf u := lt_of_le_of_ne (PU.nonneg u) (Ne.symm hpu)
      have hterm : ∀ v : V,
          negPLogP (R.pmf (u, v)) =
            (K u).pmf v * negPLogP (PU.pmf u) + PU.pmf u * negPLogP ((K u).pmf v) := by
        intro v
        rw [hR]
        by_cases hkv : (K u).pmf v = 0
        · simp [hkv, negPLogP_zero]
        · have hkv_pos : 0 < (K u).pmf v := lt_of_le_of_ne ((K u).nonneg v) (Ne.symm hkv)
          have hmul : 0 < PU.pmf u * (K u).pmf v := mul_pos hpu_pos hkv_pos
          simp only [negPLogP, not_le.mpr hmul, not_le.mpr hpu_pos, not_le.mpr hkv_pos,
            ite_false, log2_mul_pos hpu_pos hkv_pos]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (K u).sum_one, one_mul,
        ← Finset.mul_sum]
  simp_rw [hrow, Finset.sum_add_distrib]

/-- Conditional mutual information identity when `M` is independent of `X`:
    `I(X; (M, Y)) = ∑ m, PM(m) * I(X; Y | M = m)`. -/
lemma mutualInfo_indep_cond {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (PX : ProbDist α) (PM : ProbDist β) (W : β → α → ProbDist γ) :
    let Q : ProbDist (α × (β × γ)) :=
      { pmf := fun ⟨x, m, y⟩ => PX.pmf x * (PM.pmf m * (W m x).pmf y)
        nonneg := fun ⟨x, m, y⟩ => mul_nonneg (PX.nonneg x) (mul_nonneg (PM.nonneg m) ((W m x).nonneg y))
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (W _ _).sum_one, mul_one, PM.sum_one, mul_one]
          exact PX.sum_one }
    let Qm (m : β) : ProbDist (α × γ) :=
      { pmf := fun ⟨x, y⟩ => PX.pmf x * (W m x).pmf y
        nonneg := fun ⟨x, y⟩ => mul_nonneg (PX.nonneg x) ((W m x).nonneg y)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (W m _).sum_one, mul_one]
          exact PX.sum_one }
    mutualInfo Q = ∑ m : β, PM.pmf m * mutualInfo (Qm m) := by
  intro Q Qm
  have hQ_fst : Q.fst = PX := by
    apply probDist_ext; intro x
    simp only [ProbDist.fst, Q, Fintype.sum_prod_type, ← Finset.mul_sum, (W _ _).sum_one, mul_one,
      PM.sum_one]
  have hQ_snd_pmf : ∀ m y, Q.snd.pmf (m, y) = PM.pmf m * (Qm m).snd.pmf y := by
    intro m y
    simp only [ProbDist.snd, Q, Qm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  have hQ_snd : shannonEntropy Q.snd = shannonEntropy PM + ∑ m : β, PM.pmf m * shannonEntropy (Qm m).snd :=
    shannonEntropy_channel_chain PM (fun m => (Qm m).snd) Q.snd hQ_snd_pmf
  let ePerm : α × (β × γ) ≃ β × (α × γ) :=
    { toFun := fun ⟨x, m, y⟩ => (m, (x, y))
      invFun := fun ⟨m, x, y⟩ => (x, (m, y))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hQ_ent : shannonEntropy Q = shannonEntropy PM + ∑ m : β, PM.pmf m * shannonEntropy (Qm m) := by
    rw [← shannonEntropy_map_equiv ePerm Q]
    apply shannonEntropy_channel_chain PM Qm (Q.map ePerm)
    intro m ⟨x, y⟩
    simp only [ProbDist.map, Q, Qm]
    rw [Finset.sum_eq_single (x, (m, y))]
    · simp [ePerm]; ring
    · intro t _ ht
      have hne : ePerm t ≠ (m, (x, y)) := by
        rcases t with ⟨x', m', y'⟩
        intro h; apply ht
        simp only [ePerm, Equiv.coe_fn_mk, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQm_fst : ∀ m : β, (Qm m).fst = PX := by
    intro m; apply probDist_ext; intro x
    simp only [ProbDist.fst, Qm, ← Finset.mul_sum, (W m x).sum_one, mul_one]
  unfold mutualInfo
  rw [hQ_fst, hQ_snd, hQ_ent]
  have hsum_fst : shannonEntropy PX = ∑ m : β, PM.pmf m * shannonEntropy (Qm m).fst := by
    simp_rw [hQm_fst, ← Finset.sum_mul, PM.sum_one, one_mul]
  rw [hsum_fst]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- **Finite-blocklength survivor-mask genie bound:**
    `I_P(X^n; Y) ≤ ∑ m, Pr(M = m) * J_{#true(m)}(p_d, p_i)` at thinned parameters
    `(λ p_d + (1 - λ), λ p_i)`. -/
theorem idsMI_thin_le_expected_idsMaxMI {pd pi lam : ℝ}
    (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    idsMI (lam * pd + (1 - lam)) (lam * pi) n P ≤
      ∑ m : Fin n → Bool, (∏ i : Fin n, maskProb1 lam (m i)) * idsMaxMI pd pi (maskCount m) := by
  have hpd' : 0 ≤ lam * pd + (1 - lam) := by nlinarith
  have hpi' : 0 ≤ lam * pi := mul_nonneg hl0 hpi
  have hp' : (lam * pd + (1 - lam)) + lam * pi ≤ 1 := by nlinarith
  rw [idsMI_eq_mutualInfo _ _ hpd' hpi' hp' n P]
  let PM1 : ProbDist Bool :=
    { pmf := maskProb1 lam
      nonneg := maskProb1_nonneg hl0 hl1
      sum_one := maskProb1_sum_one lam }
  let PM : ProbDist (Fin n → Bool) := iidDist PM1 n
  let W (m : Fin n → Bool) (x : Fin n → Bool) : ProbDist (OutType n) :=
    (idsChannelDist pd pi hpd hpi hp (maskCount m) (maskSubseq m x)).map (liftOut (maskCount_le m))
  let Q : ProbDist ((Fin n → Bool) × ((Fin n → Bool) × OutType n)) :=
    { pmf := fun ⟨x, m, y⟩ => P.pmf x * (PM.pmf m * (W m x).pmf y)
      nonneg := fun ⟨x, m, y⟩ => mul_nonneg (P.nonneg x) (mul_nonneg (PM.nonneg m) ((W m x).nonneg y))
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (W _ _).sum_one, mul_one, PM.sum_one, mul_one]
        exact P.sum_one }
  -- Show `idsXYDist pd' pi' ... n P = Q.map (Prod.map id Prod.snd)`
  have hmarg : idsXYDist (lam * pd + (1 - lam)) (lam * pi) hpd' hpi' hp' n P =
      Q.map (Prod.map id Prod.snd) := by
    apply probDist_ext; intro ⟨x, y⟩
    rw [idsXYDist_pmf, idsProb_thin_eq_sum_mask]
    simp only [ProbDist.map, Prod.map, id_eq, Q]
    symm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [Fintype.sum_prod_type, Prod.mk.injEq, true_and]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.sum_eq_single y]
      · simp only [ite_true]
        have hW : (W m x).pmf y = idsProb pd pi (maskSubseqList (List.ofFn x) (List.ofFn m)) (List.ofFn y.2) := by
          simp only [W, ProbDist.map, idsChannelDist]
          by_cases hlen : y.1.1 ≤ 2 * maskCount m
          · let y0 : OutType (maskCount m) := ⟨⟨y.1.1, by omega⟩, y.2⟩
            rw [Finset.sum_eq_single y0]
            · have hl : liftOut (maskCount_le m) y0 = y := by apply outType_ext; rfl
              simp only [hl, ite_true, maskSubseq_toList]; rfl
            · intro z _ hz
              have hne : liftOut (maskCount_le m) z ≠ y := by
                intro h; apply hz; apply liftOut_injective (maskCount_le m)
                rw [h]; apply outType_ext; rfl
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hgt : 2 * (maskSubseqList (List.ofFn x) (List.ofFn m)).length < (List.ofFn y.2).length := by
              rw [maskSubseqList_length, List.length_ofFn]; omega
            rw [idsProb_eq_zero_of_length_gt _ _ hgt]
            refine Finset.sum_eq_zero (fun z _ => ?_)
            have hne : liftOut (maskCount_le m) z ≠ y := by
              intro h
              have := congrArg (fun w : OutType n => w.1.1) h
              dsimp only [liftOut] at this
              omega
            simp [hne]
        rw [hW]; rfl
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'; simp [hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmarg]
  have hdp := mutualInfo_map_right_le Q Prod.snd
  have hcond := mutualInfo_indep_cond P PM W
  -- Bound each conditional term `mutualInfo (Qm m) ≤ idsMaxMI pd pi (maskCount m)`
  have hterm : ∀ m : Fin n → Bool,
      mutualInfo ({ pmf := fun ⟨x, y⟩ => P.pmf x * (W m x).pmf y
                    nonneg := fun ⟨x, y⟩ => mul_nonneg (P.nonneg x) ((W m x).nonneg y)
                    sum_one := by
                      rw [Fintype.sum_prod_type]
                      simp_rw [← Finset.mul_sum, (W m _).sum_one, mul_one]
                      exact P.sum_one } : ProbDist ((Fin n → Bool) × OutType n)) ≤
      idsMaxMI pd pi (maskCount m) := by
    intro m
    set Qm : ProbDist ((Fin n → Bool) × OutType n) :=
      { pmf := fun ⟨x, y⟩ => P.pmf x * (W m x).pmf y
        nonneg := fun ⟨x, y⟩ => mul_nonneg (P.nonneg x) ((W m x).nonneg y)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (W m _).sum_one, mul_one]
          exact P.sum_one }
    -- Since `W m x` depends on `x` only through `maskSubseq m x`, `I(X; Y) = I(maskSubseq m X; Y)`!
    -- Even better: `Qm` maps via `(x, y) ↦ (maskSubseq m x, y)` to `(idsXYDist ... (maskCount m) (P.map (maskSubseq m))).map (Prod.map id (liftOut ...))`
    -- Wait: by Markov chain `X → maskSubseq m X → Y`, `I(X; Y) ≤ I(maskSubseq m X; Y)`?
    -- Actually `H(Y | X) = H(Y | maskSubseq m X)` because `W m x` is a function of `maskSubseq m x`!
    -- So `I(X; Y) = H(Y) - H(Y | X) = H(Y) - H(Y | maskSubseq m X) = I(maskSubseq m X; Y)`!
    set Psub : ProbDist (Fin (maskCount m) → Bool) := P.map (maskSubseq m)
    set R0 : ProbDist ((Fin (maskCount m) → Bool) × OutType (maskCount m)) :=
      idsXYDist pd pi hpd hpi hp (maskCount m) Psub
    set R : ProbDist ((Fin (maskCount m) → Bool) × OutType n) :=
      R0.map (Prod.map id (liftOut (maskCount_le m)))
    have hRsnd : R.snd = Qm.snd := by
      apply probDist_ext; intro y
      simp only [ProbDist.snd, R, R0, ProbDist.map, Prod.map, id_eq, Qm, W,
        idsChannelDist, Psub]
      simp_rw [Fintype.sum_prod_type, idsXYDist_pmf]
      have hLHS : (∑ u : Fin (maskCount m) → Bool,
          ∑ a : Fin (maskCount m) → Bool, ∑ b : OutType (maskCount m),
            if (a, liftOut (maskCount_le m) b) = (u, y) then
              (∑ x : Fin n → Bool, if maskSubseq m x = a then P.pmf x else 0) *
                idsProb pd pi (List.ofFn a) (List.ofFn b.2)
            else 0) =
          ∑ x : Fin n → Bool, P.pmf x *
            ∑ b : OutType (maskCount m),
              if liftOut (maskCount_le m) b = y then
                idsProb pd pi (List.ofFn (maskSubseq m x)) (List.ofFn b.2)
              else 0 := by
        have hstep1 : ∀ u : Fin (maskCount m) → Bool,
            (∑ a : Fin (maskCount m) → Bool, ∑ b : OutType (maskCount m),
              if (a, liftOut (maskCount_le m) b) = (u, y) then
                (∑ x : Fin n → Bool, if maskSubseq m x = a then P.pmf x else 0) *
                  idsProb pd pi (List.ofFn a) (List.ofFn b.2)
              else 0) =
            ∑ x : Fin n → Bool, if maskSubseq m x = u then
              P.pmf x * ∑ b : OutType (maskCount m),
                if liftOut (maskCount_le m) b = y then
                  idsProb pd pi (List.ofFn u) (List.ofFn b.2)
                else 0
            else 0 := by
          intro u
          rw [Finset.sum_eq_single u]
          · simp only [Prod.mk.injEq, true_and]
            trans (∑ b : OutType (maskCount m), ∑ x : Fin n → Bool,
              if maskSubseq m x = u then
                if liftOut (maskCount_le m) b = y then
                  P.pmf x * idsProb pd pi (List.ofFn u) (List.ofFn b.2)
                else 0
              else 0)
            · refine Finset.sum_congr rfl (fun b _ => ?_)
              by_cases hb : liftOut (maskCount_le m) b = y
              · simp only [hb, ite_true, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring)
              · simp [hb]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases hx : maskSubseq m x = u
              · simp only [hx, ite_true, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun b _ => by split_ifs <;> ring)
              · simp [hx]
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_eq_single (maskSubseq m x)]
        · simp
        · intro u _ hu; simp [Ne.symm hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      convert hLHS using 1
      · refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_)))
        split_ifs
        · congr 1
          exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
        · rfl
      · refine Finset.sum_congr rfl (fun x _ => ?_)
        congr 1
        refine Finset.sum_congr rfl (fun b _ => by split_ifs <;> rfl)
    have hR_pmf : ∀ u y, R.pmf (u, y) = Psub.pmf u * ((idsChannelDist pd pi hpd hpi hp (maskCount m) u).map
        (liftOut (maskCount_le m))).pmf y := by
      intro u y
      simp only [R, R0, ProbDist.map, Prod.map, id_eq, idsChannelDist]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · simp only [Prod.mk.injEq, true_and, idsXYDist_pmf, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => by split_ifs <;> ring)
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Compare conditional entropies: both equal `∑ x, P.pmf x * shannonEntropy (W m x)`!
    have hQm_cond : condEntropy (Qm.map Prod.swap) = ∑ x : Fin n → Bool, P.pmf x * shannonEntropy (W m x) := by
      have hRfst : Qm.fst = P := by
        apply probDist_ext; intro x
        simp only [ProbDist.fst, Qm, ← Finset.mul_sum, (W m x).sum_one, mul_one]
      unfold condEntropy
      rw [shannonEntropy_swap, snd_map_swap, hRfst]
      unfold shannonEntropy
      rw [Fintype.sum_prod_type]
      have hrow : ∀ x : Fin n → Bool,
          (∑ y : OutType n, negPLogP (Qm.pmf (x, y))) =
            negPLogP (P.pmf x) + P.pmf x * ∑ y : OutType n, negPLogP ((W m x).pmf y) := by
        intro x
        by_cases hpx : P.pmf x = 0
        · simp [Qm, hpx, negPLogP_zero]
        · have hpx_pos : 0 < P.pmf x := lt_of_le_of_ne (P.nonneg x) (Ne.symm hpx)
          have hterm : ∀ y : OutType n,
              negPLogP (Qm.pmf (x, y)) =
                (W m x).pmf y * negPLogP (P.pmf x) + P.pmf x * negPLogP ((W m x).pmf y) := by
            intro y
            change negPLogP (P.pmf x * (W m x).pmf y) = _
            by_cases hwy : (W m x).pmf y = 0
            · simp [hwy, negPLogP_zero]
            · have hwy_pos : 0 < (W m x).pmf y := lt_of_le_of_ne ((W m x).nonneg y) (Ne.symm hwy)
              have hmul : 0 < P.pmf x * (W m x).pmf y := mul_pos hpx_pos hwy_pos
              simp only [negPLogP, not_le.mpr hmul, not_le.mpr hpx_pos, not_le.mpr hwy_pos,
                ite_false, log2_mul_pos hpx_pos hwy_pos]
              ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (W m x).sum_one, one_mul,
            ← Finset.mul_sum]
      simp_rw [hrow, Finset.sum_add_distrib]; ring
    have hR_cond : condEntropy (R.map Prod.swap) = ∑ x : Fin n → Bool, P.pmf x * shannonEntropy (W m x) := by
      let Wsub (u : Fin (maskCount m) → Bool) : ProbDist (OutType n) :=
        (idsChannelDist pd pi hpd hpi hp (maskCount m) u).map (liftOut (maskCount_le m))
      have hRfst : R.fst = Psub := by
        apply probDist_ext; intro u
        change (∑ y : OutType n, R.pmf (u, y)) = Psub.pmf u
        simp_rw [hR_pmf]
        change (∑ y : OutType n, Psub.pmf u * (Wsub u).pmf y) = Psub.pmf u
        rw [← Finset.mul_sum, (Wsub u).sum_one, mul_one]
      have h1 : condEntropy (R.map Prod.swap) = ∑ u : Fin (maskCount m) → Bool, Psub.pmf u * shannonEntropy (Wsub u) := by
        unfold condEntropy
        rw [shannonEntropy_swap, snd_map_swap, hRfst]
        unfold shannonEntropy
        rw [Fintype.sum_prod_type]
        have hrow : ∀ u : Fin (maskCount m) → Bool,
            (∑ y : OutType n, negPLogP (R.pmf (u, y))) =
              negPLogP (Psub.pmf u) + Psub.pmf u * ∑ y : OutType n, negPLogP ((Wsub u).pmf y) := by
          intro u
          by_cases hpu : Psub.pmf u = 0
          · simp [hR_pmf, hpu, negPLogP_zero]
          · have hpu_pos : 0 < Psub.pmf u := lt_of_le_of_ne (Psub.nonneg u) (Ne.symm hpu)
            have hterm : ∀ y : OutType n,
                negPLogP (R.pmf (u, y)) =
                  (Wsub u).pmf y * negPLogP (Psub.pmf u) + Psub.pmf u * negPLogP ((Wsub u).pmf y) := by
              intro y
              rw [hR_pmf]
              by_cases hwy : (Wsub u).pmf y = 0
              · simp [Wsub, hwy, negPLogP_zero]
              · have hwy_pos : 0 < (Wsub u).pmf y := lt_of_le_of_ne ((Wsub u).nonneg y) (Ne.symm hwy)
                have hmul : 0 < Psub.pmf u * (Wsub u).pmf y := mul_pos hpu_pos hwy_pos
                simp only [Wsub, negPLogP, not_le.mpr hmul, not_le.mpr hpu_pos, not_le.mpr hwy_pos,
                  ite_false, log2_mul_pos hpu_pos hwy_pos]
                ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (Wsub u).sum_one, one_mul,
              ← Finset.mul_sum]
        simp_rw [hrow, Finset.sum_add_distrib]; ring
      rw [h1]
      simp only [Psub, ProbDist.map, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_eq_single (maskSubseq m x)]
      · simp [W, Wsub]
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hMI_eq : mutualInfo Qm = mutualInfo R := by
      have h1 : mutualInfo Qm = shannonEntropy Qm.snd - condEntropy (Qm.map Prod.swap) := by
        rw [← mutualInfo_swap Qm]; unfold mutualInfo condEntropy
        rw [fst_map_swap, shannonEntropy_swap]; ring
      have h2 : mutualInfo R = shannonEntropy R.snd - condEntropy (R.map Prod.swap) := by
        rw [← mutualInfo_swap R]; unfold mutualInfo condEntropy
        rw [fst_map_swap, shannonEntropy_swap]; ring
      rw [h1, h2, hRsnd, hQm_cond, hR_cond]
    have hR_le : mutualInfo R ≤ mutualInfo R0 := mutualInfo_map_right_le R0 (liftOut (maskCount_le m))
    calc mutualInfo Qm = mutualInfo R := hMI_eq
      _ ≤ mutualInfo R0 := hR_le
      _ = idsMI pd pi (maskCount m) Psub := (idsMI_eq_mutualInfo pd pi hpd hpi hp (maskCount m) Psub).symm
      _ ≤ idsMaxMI pd pi (maskCount m) := idsMI_le_idsMaxMI hpd hpi hp (maskCount m) Psub
  calc mutualInfo (Q.map (Prod.map id Prod.snd))
      ≤ mutualInfo Q := hdp
    _ = ∑ m : Fin n → Bool, PM.pmf m * mutualInfo _ := hcond
    _ ≤ ∑ m : Fin n → Bool, (∏ i : Fin n, maskProb1 lam (m i)) * idsMaxMI pd pi (maskCount m) := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        exact mul_le_mul_of_nonneg_left (hterm m) (PM.nonneg m)

/-! ### Proof of `(TD)` and Lemma 3 -/

/-- Expected number of survivors under `i.i.d. Bern(λ)` is `n * λ`. -/
lemma expected_maskCount {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (n : ℕ) :
    ∑ m : Fin n → Bool, (∏ i : Fin n, maskProb1 lam (m i)) * (maskCount m : ℝ) = (n : ℝ) * lam := by
  let PM1 : ProbDist Bool :=
    { pmf := maskProb1 lam
      nonneg := maskProb1_nonneg hl0 hl1
      sum_one := maskProb1_sum_one lam }
  have hcast : ∀ m : Fin n → Bool, (maskCount m : ℝ) = ∑ i : Fin n, if m i = true then (1 : ℝ) else 0 := by
    intro m; unfold maskCount; simp
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      (∑ m : Fin n → Bool, (∏ j : Fin n, maskProb1 lam (m j)) * (if m i = true then (1 : ℝ) else 0)) = lam := by
    intro i
    have h := iidDist_sum_coord PM1 (fun b : Bool => if b = true then (1 : ℝ) else 0) i
    change ∑ m : Fin n → Bool, (iidDist PM1 n).pmf m * (if m i = true then (1 : ℝ) else 0) = lam
    rw [h]
    simp [PM1, maskProb1]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Lemma 3 (Deletion-Vertex Thinning `(TD)`):**
    `C_IDS(λ p + (1 - λ)(1, 0)) ≤ λ C_IDS(p)` holds unconditionally for all `p ∈ Δ` and `λ ∈ [0, 1]`. -/
theorem TD_holds : TD := by
  intro pd pi lam hpd hpi hp hl0 hl1
  simp only [mul_one, mul_zero, add_zero]
  have hpd' : 0 ≤ lam * pd + (1 - lam) := by nlinarith
  have hpi' : 0 ≤ lam * pi := mul_nonneg hl0 hpi
  have hp' : (lam * pd + (1 - lam)) + lam * pi ≤ 1 := by nlinarith
  -- Show `idsCapacity (lam * pd + (1 - lam)) (lam * pi) ≤ lam * (idsCapacity pd pi + ε)` for every `ε > 0`
  suffices hε : ∀ ε : ℝ, 0 < ε →
      idsCapacity (lam * pd + (1 - lam)) (lam * pi) ≤ lam * (idsCapacity pd pi + ε) by
    by_contra hlt
    push_neg at hlt
    rcases eq_or_lt_of_le hl0 with rfl | hl_pos
    · have := hε 1 one_pos; simp at this hlt; linarith
    · set δ := (idsCapacity (lam * pd + (1 - lam)) (lam * pi) - lam * idsCapacity pd pi) / (2 * lam)
      have hδ : 0 < δ := div_pos (by linarith) (by positivity)
      have hle := hε δ hδ
      have hcalc : lam * (idsCapacity pd pi + δ) =
          (idsCapacity (lam * pd + (1 - lam)) (lam * pi) + lam * idsCapacity pd pi) / 2 := by
        dsimp only [δ]; field_simp; ring
      linarith
  intro ε hε
  have htend := idsCapacity_eq_tendsto hpd hpi hp
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨j₀, hj₀⟩ := htend ε hε
  have hbound : ∀ j : ℕ, idsMaxMI pd pi j ≤ (j₀ : ℝ) + (j : ℝ) * (idsCapacity pd pi + ε) := by
    intro j
    by_cases hj : j₀ ≤ j
    · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp [idsMaxMI_zero hpd hpi hp]
      · have hd := hj₀ j hj
        rw [Real.dist_eq, abs_lt] at hd
        have hj_r : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
        have hle : idsMaxMI pd pi j ≤ (j : ℝ) * (idsCapacity pd pi + ε) := by
          have := (div_lt_iff₀ hj_r).mp (by linarith : idsMaxMI pd pi j / (j : ℝ) < idsCapacity pd pi + ε)
          linarith
        have hj0_nonneg : (0 : ℝ) ≤ (j₀ : ℝ) := Nat.cast_nonneg j₀
        linarith
    · have hj_lt : j < j₀ := not_le.mp hj
      have h1 : idsMaxMI pd pi j ≤ (j : ℝ) := idsMaxMI_le_n hpd hpi hp j
      have h2 : (j : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj_lt.le
      have h3 : 0 ≤ (j : ℝ) * (idsCapacity pd pi + ε) :=
        mul_nonneg (Nat.cast_nonneg j) (by linarith [idsCapacity_nonneg pd pi])
      linarith
  -- For every `n ≥ 1`, `J_n(pd', pi') / n ≤ j₀ / n + lam * (C_IDS(p) + ε)`
  have hthin_n : ∀ n : ℕ, 0 < n →
      idsMaxMI (lam * pd + (1 - lam)) (lam * pi) n / (n : ℝ) ≤
        (j₀ : ℝ) / (n : ℝ) + lam * (idsCapacity pd pi + ε) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsup : idsMaxMI (lam * pd + (1 - lam)) (lam * pi) n ≤
        (j₀ : ℝ) + (n : ℝ) * lam * (idsCapacity pd pi + ε) := by
      apply csSup_le
      · exact ⟨_, ⟨ProbDist.uniform, rfl⟩⟩
      · rintro r ⟨P, rfl⟩
        calc idsMI (lam * pd + (1 - lam)) (lam * pi) n P
            ≤ ∑ m : Fin n → Bool, (∏ i : Fin n, maskProb1 lam (m i)) * idsMaxMI pd pi (maskCount m) :=
              idsMI_thin_le_expected_idsMaxMI hpd hpi hp hl0 hl1 n P
          _ ≤ ∑ m : Fin n → Bool, (∏ i : Fin n, maskProb1 lam (m i)) *
                ((j₀ : ℝ) + (maskCount m : ℝ) * (idsCapacity pd pi + ε)) := by
              refine Finset.sum_le_sum (fun m _ => ?_)
              exact mul_le_mul_of_nonneg_left (hbound (maskCount m))
                (Finset.prod_nonneg (fun i _ => maskProb1_nonneg hl0 hl1 (m i)))
          _ = (j₀ : ℝ) + (n : ℝ) * lam * (idsCapacity pd pi + ε) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
              have hsum1 : (∑ m : Fin n → Bool, ∏ i : Fin n, maskProb1 lam (m i)) = 1 := by
                rw [← Fintype.prod_sum]
                simp only [maskProb1_sum_one, Finset.prod_const_one]
              rw [hsum1, one_mul, expected_maskCount hl0 hl1 n]
    rw [div_le_iff₀ hn_pos]
    calc idsMaxMI (lam * pd + (1 - lam)) (lam * pi) n
        ≤ (j₀ : ℝ) + (n : ℝ) * lam * (idsCapacity pd pi + ε) := hsup
      _ = ((j₀ : ℝ) / (n : ℝ) + lam * (idsCapacity pd pi + ε)) * (n : ℝ) := by
          field_simp
  have htend' := idsCapacity_eq_tendsto hpd' hpi' hp'
  have hrhs : Filter.Tendsto (fun n : ℕ => (j₀ : ℝ) / (n : ℝ) + lam * (idsCapacity pd pi + ε))
      Filter.atTop (nhds (0 + lam * (idsCapacity pd pi + ε))) :=
    (tendsto_const_div_atTop_nhds_zero_nat (j₀ : ℝ)).add tendsto_const_nhds
  rw [zero_add] at hrhs
  exact le_of_tendsto_of_tendsto htend' hrhs (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact hthin_n n (by omega))

/-- **Theorem 5(2) (Full Reduction via Lemma 3):**
    Global convexity on all zero-edge chords is equivalent to `(TI)` alone. -/
theorem edgeChords_iff_TI : EdgeChords ↔ TI :=
  ⟨fun h => (edgeChords_iff.mp h).2, fun hI => edgeChords_iff.mpr ⟨TD_holds, hI⟩⟩

/-! ### Radial capacity `C(ρ, u)` and radial limit `L(u)` (Lemma 3) -/

/-- Polar/radial capacity parameterization `C(ρ, u) := C_IDS(1 - ρ, ρ(1 - u))`. -/
noncomputable def radialCap (ρ u : ℝ) : ℝ :=
  idsCapacity (1 - ρ) (ρ * (1 - u))

/-- **Lemma 3 (Monotonicity):** for every `u ∈ [0, 1]`, `ρ ↦ C(ρ, u) / ρ` is nondecreasing on `(0, 1]`. -/
theorem radialCap_div_monotone {u ρ₁ ρ₂ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hρ₁ : 0 < ρ₁) (h12 : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ ≤ 1) :
    radialCap ρ₁ u / ρ₁ ≤ radialCap ρ₂ u / ρ₂ := by
  have hρ₂_pos : 0 < ρ₂ := lt_of_lt_of_le hρ₁ h12
  set lam := ρ₁ / ρ₂
  have hl0 : 0 ≤ lam := div_nonneg hρ₁.le hρ₂_pos.le
  have hl1 : lam ≤ 1 := (div_le_one hρ₂_pos).mpr h12
  have hpd : 0 ≤ 1 - ρ₂ := by linarith
  have hpi : 0 ≤ ρ₂ * (1 - u) := mul_nonneg hρ₂_pos.le (by linarith)
  have hp : (1 - ρ₂) + ρ₂ * (1 - u) ≤ 1 := by nlinarith
  have htd := TD_holds (1 - ρ₂) (ρ₂ * (1 - u)) lam hpd hpi hp hl0 hl1
  have e1 : lam * (1 - ρ₂) + (1 - lam) * 1 = 1 - ρ₁ := by
    dsimp only [lam]; field_simp; ring
  have e2 : lam * (ρ₂ * (1 - u)) + (1 - lam) * 0 = ρ₁ * (1 - u) := by
    dsimp only [lam]; field_simp; ring
  rw [e1, e2] at htd
  change radialCap ρ₁ u ≤ (ρ₁ / ρ₂) * radialCap ρ₂ u at htd
  rw [div_le_div_iff₀ hρ₁ hρ₂_pos]
  have hmul : radialCap ρ₁ u * ρ₂ ≤ ρ₁ * radialCap ρ₂ u := by
    have := mul_le_mul_of_nonneg_right htd hρ₂_pos.le
    have heq : (ρ₁ / ρ₂) * radialCap ρ₂ u * ρ₂ = ρ₁ * radialCap ρ₂ u := by field_simp
    linarith
  linarith

/-- **Lemma 3 (Radial upper bound):** `C(ρ, u) ≤ ρ * C(1, u)` for all `ρ ∈ (0, 1]` and `u ∈ [0, 1]`. -/
theorem radialCap_le_mul {u ρ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    radialCap ρ u ≤ ρ * radialCap 1 u := by
  have h := radialCap_div_monotone hu0 hu1 hρ0 hρ1 le_rfl
  rw [div_one, div_le_iff₀ hρ0] at h
  linarith

/-- Dalai-type radial limit `L(u) := inf_{0 < ρ ≤ 1} C(ρ, u) / ρ`. -/
noncomputable def radialLimit (u : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ r = radialCap ρ u / ρ }

lemma radialLimit_le {u ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    radialLimit u ≤ radialCap ρ u / ρ := by
  unfold radialLimit
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨ρ', hρ'0, _, rfl⟩
    exact div_nonneg (idsCapacity_nonneg _ _) hρ'0.le
  · exact ⟨ρ, hρ0, hρ1, rfl⟩

/-- **Lemma 3 (Existence of radial limit):**
    `L(u) = lim_{ρ ↓ 0} C(ρ, u) / ρ = inf_{0 < ρ ≤ 1} C(ρ, u) / ρ`. -/
theorem radialLimit_tendsto {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Filter.Tendsto (fun ρ : ℝ => radialCap ρ u / ρ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (radialLimit u)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- By definition of `sInf`, there exists `ρ₀ ∈ (0, 1]` with `C(ρ₀, u)/ρ₀ < L(u) + ε`
  have hne : ({ r : ℝ | ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ r = radialCap ρ u / ρ }).Nonempty :=
    ⟨radialCap 1 u / 1, 1, one_pos, le_rfl, rfl⟩
  have hlt : radialLimit u < radialLimit u + ε := by linarith
  obtain ⟨r, ⟨ρ₀, hρ₀0, hρ₀1, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
  refine ⟨ρ₀, hρ₀0, ?_⟩
  intro ρ hρ_pos hdist
  have hρ_lt : ρ < ρ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos] at hdist
    exact hdist
  have hρ1 : ρ ≤ 1 := le_trans hρ_lt.le hρ₀1
  have h1 : radialLimit u ≤ radialCap ρ u / ρ := radialLimit_le hρ_pos hρ1
  have h2 : radialCap ρ u / ρ ≤ radialCap ρ₀ u / ρ₀ :=
    radialCap_div_monotone hu0 hu1 hρ_pos hρ_lt.le hρ₀1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
