import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.Model
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.Divergence
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.PoissonEnv
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.PoissonChi2
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.ActivePoint

open scoped BigOperators

namespace InfoTheory.PaperProofs.CommConstrainedClosenessTesting

/-! ### Helper inequalities for Theorem 4 -/

/-- Elementary bound `cosh(x) - 1 ≤ 0.55 * x^2` for `x ∈ [0, 1/10]`. -/
lemma cosh_sub_one_le_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 10) :
    Real.cosh x - 1 ≤ (55 / 100 : ℝ) * x ^ 2 := by
  let f : ℝ → ℝ := fun t => (55 / 100 : ℝ) * t ^ 2 - (Real.cosh t - 1)
  let f' : ℝ → ℝ := fun t => (11 / 10 : ℝ) * t - Real.sinh t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => (55 / 100 : ℝ) * s ^ 2) ((11 / 10 : ℝ) * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul (55 / 100 : ℝ)
      convert this using 1; ring
    have hd2 : HasDerivAt (fun s : ℝ => Real.cosh s - 1) (Real.sinh t) t := by
      have h1 : HasDerivAt (fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2 - 1)
          ((Real.exp t + Real.exp (-t) * (-1)) / 2) t := by
        have ha := Real.hasDerivAt_exp t
        have hb := (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id' t).neg)
        exact ((ha.add hb).div_const 2).sub_const 1
      have hfun : (fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2 - 1) = fun s => Real.cosh s - 1 := by
        funext s; rw [Real.cosh_eq]
      rw [hfun] at h1
      convert h1 using 1
      rw [Real.sinh_eq]; ring
    exact hd1.sub hd2
  have hf'_deriv : ∀ t : ℝ, HasDerivAt f' ((11 / 10 : ℝ) - Real.cosh t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => (11 / 10 : ℝ) * s) (11 / 10 : ℝ) t := by
      simpa using (hasDerivAt_id' t).const_mul (11 / 10 : ℝ)
    have hd2 : HasDerivAt Real.sinh (Real.cosh t) t := by
      have h1 : HasDerivAt (fun s : ℝ => (Real.exp s - Real.exp (-s)) / 2)
          ((Real.exp t - Real.exp (-t) * (-1)) / 2) t := by
        have ha := Real.hasDerivAt_exp t
        have hb := (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id' t).neg)
        exact (ha.sub hb).div_const 2
      have hfun : (fun s : ℝ => (Real.exp s - Real.exp (-s)) / 2) = Real.sinh := by
        funext s; rw [Real.sinh_eq]
      rw [hfun] at h1
      convert h1 using 1
      rw [Real.cosh_eq]; ring
    exact hd1.sub hd2
  have hcosh_le : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10), Real.cosh t ≤ 11 / 10 := by
    intro t ht
    rw [Real.cosh_eq]
    have hexp_neg : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have h1mt : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hexp_pos : Real.exp t ≤ 10 / 9 := by
      have hprod : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hge : (9 / 10 : ℝ) ≤ Real.exp (-t) := by linarith [ht.2, h1mt]
      have := mul_le_mul_of_nonneg_left hge (Real.exp_pos t).le
      linarith
    linarith
  have hf'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10), 0 ≤ f' t := by
    intro t ht
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 10))
      (fun s _ => (hf'_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hf'_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hf'_deriv s).deriv]
        linarith [hcosh_le s (interior_subset hs)])
    have hle := hmono (Set.left_mem_Icc.mpr (by norm_num)) ht ht.1
    have h0 : f' 0 = 0 := by simp [f']
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 10))
    (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
    (fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(hf_deriv s).deriv]
      exact hf'_nonneg s (interior_subset hs))
  have hle := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx0, hx1⟩ hx0
  have h0 : f 0 = 0 := by simp [f]
  simp only [f] at hle
  linarith [h0, hle]

set_option maxHeartbeats 800000 in
/-- Product-distribution KL tensorization for countable distributions on `Fin h → α`. -/
lemma klCount_prod_pow {α : Type*} (h : ℕ) {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hp1 : HasSum p 1) (hq1 : HasSum q 1)
    (hkl_sum : Summable (fun x => klTermNonneg (p x) (q x))) :
    HasSum (fun y : Fin h → α => ∏ i : Fin h, p (y i)) 1 ∧
    HasSum (fun y : Fin h → α => ∏ i : Fin h, q (y i)) 1 ∧
    Summable (fun y : Fin h → α => klTermNonneg (∏ i : Fin h, p (y i)) (∏ i : Fin h, q (y i))) ∧
    klCount (fun y : Fin h → α => ∏ i : Fin h, p (y i))
            (fun y : Fin h → α => ∏ i : Fin h, q (y i)) =
      (h : ℝ) * klCount p q := by
  -- First prove the binary product lemma on `β × α`.
  have hbin : ∀ {β : Type _} {p1 q1 : β → ℝ},
      (∀ b, 0 ≤ p1 b) → (∀ b, 0 < q1 b) →
      HasSum p1 1 → HasSum q1 1 →
      Summable (fun b => klTermNonneg (p1 b) (q1 b)) →
      HasSum (fun z : β × α => p1 z.1 * p z.2) 1 ∧
      HasSum (fun z : β × α => q1 z.1 * q z.2) 1 ∧
      Summable (fun z : β × α => klTermNonneg (p1 z.1 * p z.2) (q1 z.1 * q z.2)) ∧
      klCount (fun z : β × α => p1 z.1 * p z.2) (fun z : β × α => q1 z.1 * q z.2) =
        klCount p1 q1 + klCount p q := by
    intro β p1 q1 hp1_nn hq1_pos hp1_sum hq1_sum hkl1_sum
    have hP := hasSum_prod_mul hp1_sum hp1 hp1_nn hp
    have hQ := hasSum_prod_mul hq1_sum hq1 (fun b => (hq1_pos b).le) (fun x => (hq x).le)
    simp only [mul_one] at hP hQ
    -- Identity: `klTermNonneg (a*c) (b*d) = c * klTermNonneg a b + a * klTermNonneg c d + (c - d) * (a - b)`
    -- Wait: let's check!
    -- `klTerm(a*c, b*d) = c * klTerm(a, b) + a * klTerm(c, d)`!
    -- So `klTermNonneg(a*c, b*d) = c * klTermNonneg(a, b) + a * klTermNonneg(c, d) - (a*c - b*d) + c*(a-b) + a*(c-d)`
    -- `= c * klTermNonneg(a, b) + a * klTermNonneg(c, d) + (a - b) * (c - d)`?
    -- Check: `c(a-b) + a(c-d) - (ac - bd) = ac - bc + ac - ad - ac + bd = ac - bc - ad + bd = (a - b)(c - d)`! YES!
    have hdecomp : ∀ (a b c d : ℝ), 0 ≤ a → 0 < b → 0 ≤ c → 0 < d →
        klTermNonneg (a * c) (b * d) =
          c * klTermNonneg a b + a * klTermNonneg c d + (a - b) * (c - d) := by
      intro a b c d ha hb hc hd
      unfold klTermNonneg klTerm
      by_cases ha0 : a = 0
      · simp [ha0]; ring
      · by_cases hc0 : c = 0
        · simp [hc0]; ring
        · have hac : a * c ≠ 0 := mul_ne_zero ha0 hc0
          simp only [ha0, hc0, hac, ↓reduceIte]
          have hdiv : a * c / (b * d) = (a / b) * (c / d) := by ring
          have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          rw [hdiv, Real.log_mul (div_pos hap hb).ne' (div_pos hcp hd).ne']
          ring
    have h1 : HasSum (fun z : β × α => p z.2 * klTermNonneg (p1 z.1) (q1 z.1)) (klCount p1 q1) := by
      have h := hasSum_prod_mul hkl1_sum.hasSum hp1
        (fun b => klTermNonneg_nonneg (hp1_nn b) (hq1_pos b).le (Or.inr (hq1_pos b))) hp
      rw [mul_one] at h
      exact h.congr_fun fun z => by ring
    have h2 : HasSum (fun z : β × α => p1 z.1 * klTermNonneg (p z.2) (q z.2)) (klCount p q) := by
      have h := hasSum_prod_mul hp1_sum hkl_sum.hasSum
        hp1_nn (fun x => klTermNonneg_nonneg (hp x) (hq x).le (Or.inr (hq x)))
      rw [one_mul] at h
      exact h
    have h3 : HasSum (fun z : β × α => (p1 z.1 - q1 z.1) * (p z.2 - q z.2)) 0 := by
      have hpp := hasSum_prod_mul hp1_sum hp1 hp1_nn hp
      have hpq := hasSum_prod_mul hp1_sum hq1 hp1_nn (fun x => (hq x).le)
      have hqp := hasSum_prod_mul hq1_sum hp1 (fun b => (hq1_pos b).le) hp
      have hqq := hasSum_prod_mul hq1_sum hq1 (fun b => (hq1_pos b).le) (fun x => (hq x).le)
      have h := (hpp.sub hpq).sub (hqp.sub hqq)
      have h0 : (1 * 1 - 1 * 1) - (1 * 1 - 1 * 1) = (0 : ℝ) := by norm_num
      rw [h0] at h
      exact h.congr_fun fun z => by ring
    have htot := (h1.add h2).add h3
    simp only [add_zero] at htot
    have htot' : HasSum (fun z : β × α => klTermNonneg (p1 z.1 * p z.2) (q1 z.1 * q z.2))
        (klCount p1 q1 + klCount p q) :=
      htot.congr_fun fun z => hdecomp (p1 z.1) (q1 z.1) (p z.2) (q z.2)
        (hp1_nn z.1) (hq1_pos z.1) (hp z.2) (hq z.2)
    exact ⟨hP, hQ, htot'.summable, htot'.tsum_eq⟩
  induction h with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact hasSum_unique _
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact hasSum_unique _
    · exact (hasSum_fintype _).summable
    · unfold klCount klTermNonneg klTerm
      simp
  | succ h ih =>
    rcases ih with ⟨ihP, ihQ, ihSum, ihKL⟩
    let e : (Fin (h + 1) → α) ≃ (Fin h → α) × α :=
      { toFun := fun y => (fun i : Fin h => y i.castSucc, y (Fin.last h))
        invFun := fun z i => if hi : i.1 < h then z.1 ⟨i.1, hi⟩ else z.2
        left_inv := fun y => by
          funext i
          dsimp only
          split_ifs with hi
          · rfl
          · have hi_lt : i.1 < h + 1 := i.2
            have : i = Fin.last h := Fin.ext (by simp [Fin.last]; omega)
            rw [this]
        right_inv := fun z => by
          rcases z with ⟨y, a⟩
          ext i
          · simp [i.2]
          · simp [Fin.last] }
    have hprod_eq : ∀ (f : α → ℝ) (z : (Fin h → α) × α),
        (∏ i : Fin (h + 1), f (e.symm z i)) = (∏ i : Fin h, f (z.1 i)) * f z.2 := by
      intro f z
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [e, i.2]
      · simp [e, Fin.last]
    have hstep := hbin (β := Fin h → α) (p1 := fun y : Fin h → α => ∏ i, p (y i))
      (q1 := fun y : Fin h → α => ∏ i, q (y i))
      (fun y => Finset.prod_nonneg fun i _ => hp (y i))
      (fun y => Finset.prod_pos fun i _ => hq (y i))
      ihP ihQ ihSum
    rcases hstep with ⟨hP, hQ, hS, hKL⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← e.symm.hasSum_iff]; exact hP.congr_fun fun z => hprod_eq p z
    · rw [← e.symm.hasSum_iff]; exact hQ.congr_fun fun z => hprod_eq q z
    · rw [← e.symm.summable_iff]
      exact hS.congr fun z => by simp only [Function.comp_apply, hprod_eq]
    · unfold klCount
      have htsum : (∑' y : Fin (h + 1) → α, klTermNonneg (∏ i : Fin (h + 1), p (y i)) (∏ i : Fin (h + 1), q (y i))) =
          ∑' z : (Fin h → α) × α, klTermNonneg (∏ i : Fin (h + 1), p (e.symm z i)) (∏ i : Fin (h + 1), q (e.symm z i)) :=
        (e.symm.tsum_eq (fun y => klTermNonneg (∏ i : Fin (h + 1), p (y i)) (∏ i : Fin (h + 1), q (y i)))).symm
      rw [htsum]
      have heq : (fun z : (Fin h → α) × α =>
          klTermNonneg (∏ i : Fin (h + 1), p (e.symm z i)) (∏ i : Fin (h + 1), q (e.symm z i))) =
          (fun z => klTermNonneg ((∏ i : Fin h, p (z.1 i)) * p z.2)
                                 ((∏ i : Fin h, q (z.1 i)) * q z.2)) := by
        funext z; simp only [hprod_eq]
      rw [heq]
      change klCount (fun z : (Fin h → α) × α => (∏ i : Fin h, p (z.1 i)) * p z.2)
                     (fun z : (Fin h → α) × α => (∏ i : Fin h, q (z.1 i)) * q z.2) = _
      rw [hKL, ihKL]
      unfold klCount
      push_cast; ring

/-- Chebyshev tail bound for `N ~ Poi(λ)` below `m`:
    if `0 < λ` and `m < λ`, then `∑'_{r < m} poisPMF λ r ≤ λ / (λ - m)^2`. -/
lemma pois_lower_tail_chebyshev {lam : ℝ} {m : ℕ} (hlam : 0 < lam) (hm : (m : ℝ) < lam) :
    (∑' r : ℕ, if r < m then poisPMF lam r else 0) ≤ lam / (lam - (m : ℝ)) ^ 2 := by
  have hvar : HasSum (fun r : ℕ => poisPMF lam r * ((r : ℝ) - lam) ^ 2) lam := by
    have h1 := hasSum_poisPMF_mul_sq lam
    have h2 := (hasSum_poisPMF_mul_nat lam).mul_left (-(2 * lam))
    have h3 := (hasSum_poisPMF lam).mul_right (lam ^ 2)
    have h := (h1.add h2).add h3
    have hval : (lam ^ 2 + lam) + -(2 * lam) * lam + 1 * lam ^ 2 = lam := by ring
    rw [hval] at h
    exact h.congr_fun fun r => by ring
  have hsum_ind : Summable (fun r : ℕ => if r < m then poisPMF lam r else 0) :=
    Summable.of_nonneg_of_le (fun r => by split_ifs <;> [exact poisPMF_nonneg hlam.le r; exact le_rfl])
      (fun r => by split_ifs <;> [exact le_rfl; exact poisPMF_nonneg hlam.le r]) (summable_poisPMF lam)
  have hdiff_pos : 0 < lam - (m : ℝ) := sub_pos.mpr hm
  have hdiv_pos : 0 < (lam - (m : ℝ)) ^ 2 := pow_pos hdiff_pos 2
  calc
    (∑' r : ℕ, if r < m then poisPMF lam r else 0)
      ≤ ∑' r : ℕ, (poisPMF lam r * ((r : ℝ) - lam) ^ 2) / (lam - (m : ℝ)) ^ 2 := by
        refine hsum_ind.tsum_le_tsum (fun r => ?_) (hvar.summable.div_const ((lam - (m : ℝ)) ^ 2))
        split_ifs with hr
        · rw [le_div_iff₀ hdiv_pos]
          have hrm : (r : ℝ) < (m : ℝ) := by exact_mod_cast hr
          have hsq : (lam - (m : ℝ)) ^ 2 ≤ ((r : ℝ) - lam) ^ 2 := by nlinarith only [hrm, hm]
          exact mul_le_mul_of_nonneg_left hsq (poisPMF_nonneg hlam.le r)
        · exact div_nonneg (mul_nonneg (poisPMF_nonneg hlam.le r) (sq_nonneg _)) hdiv_pos.le
    _ = lam / (lam - (m : ℝ)) ^ 2 := by rw [tsum_div_const, hvar.tsum_eq]

/-- Poissonization/shuffling identity for a single group of `m` i.i.d. draws from a distribution `P`
    on `Fin k` supported on `{0, ..., 2h - 1}`:
    for any `P : Dist k` supported on `[2h]`, any `L > 0`, `t > 0`, and any function `g : (Fin m → Fin k) → ℝ`,
    summing over all count vectors `c : Fin h → Fin 2 → ℕ` with total count `m` of
    `(∏ i, poisPMF (2t L P(2i)) (c i 0) * poisPMF (2t L P(2i+1)) (c i 1)) * avg_{hist(x) = c} g(x)`
    equals `poisPMF (2t L) m * ∑ x : Fin m → Fin k, prodProb P x * g x`!
    We state this directly as a finite-sum identity over `x : Fin m → Fin k`! -/
def histOf {k h m : ℕ} (x : Fin m → Fin k) : Fin h → Fin 2 → ℕ :=
  fun i j => (Finset.univ.filter (fun r : Fin m => (x r).1 = 2 * i.1 + j.1)).card

lemma sum_histOf {k h m : ℕ} (x : Fin m → Fin k) (hx : ∀ r, (x r).1 < 2 * h) :
    ∑ i : Fin h, (histOf x i 0 + histOf x i 1) = m := by
  unfold histOf
  have h1 : ∀ i : Fin h,
      (Finset.univ.filter (fun r : Fin m => (x r).1 = 2 * i.1 + 0)).card +
      (Finset.univ.filter (fun r : Fin m => (x r).1 = 2 * i.1 + 1)).card =
      (Finset.univ.filter (fun r : Fin m => (x r).1 / 2 = i.1)).card := by
    intro i
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun r _ h1 h2 => by omega)]
    congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  simp_rw [Fin.val_zero, Fin.val_one, h1]
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin h)))
    (f := fun r : Fin m => (⟨(x r).1 / 2, by have := hx r; omega⟩ : Fin h))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  calc
    ∑ i : Fin h, (Finset.univ.filter (fun r : Fin m => (x r).1 / 2 = i.1)).card
      = ∑ i : Fin h, (Finset.univ.filter (fun r : Fin m => (⟨(x r).1 / 2, by have := hx r; omega⟩ : Fin h) = i)).card := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
    _ = m := hpart.symm

/-- The number of sequences `x : Fin m → Fin k` (with `x r < 2h`) having a given histogram `c`
    with `∑ i, (c i 0 + c i 1) = m` is `m! / ∏ i, (c i 0)! * (c i 1)!`. -/
lemma card_histOf_eq {k h m : ℕ} (hk : 2 * h ≤ k) (c : Fin h → Fin 2 → ℕ)
    (hsum : ∑ i : Fin h, (c i 0 + c i 1) = m) :
    ((Finset.univ.filter (fun x : Fin m → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = c)).card : ℝ) *
      (∏ i : Fin h, ((c i 0).factorial : ℝ) * ((c i 1).factorial : ℝ)) =
    (m.factorial : ℝ) := by
  classical
  -- Prove by strong induction on `m` using the multinomial recurrence!
  -- Actually, even simpler: prove in `ℕ` by induction on `m`!
  suffices hnat : (Finset.univ.filter (fun x : Fin m → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = c)).card *
      (∏ i : Fin h, (c i 0).factorial * (c i 1).factorial) = m.factorial by
    have := congrArg (fun n : ℕ => (n : ℝ)) hnat
    push_cast at this
    exact this
  induction m generalizing c with
  | zero =>
    have hc0 : ∀ i j, c i j = 0 := by
      intro i j
      have h0 : ∀ i : Fin h, c i 0 + c i 1 = 0 := fun i =>
        (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> have := h0 i <;> omega
    have hfilt : (Finset.univ.filter (fun x : Fin 0 → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = c)).card = 1 := by
      have : Finset.univ.filter (fun x : Fin 0 → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = c) =
          {Fin.elim0} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext r; exact Fin.elim0 r
        · intro hx; subst hx
          refine ⟨fun r => Fin.elim0 r, ?_⟩
          funext i j; simp [histOf, hc0 i j]
      rw [this, Finset.card_singleton]
    rw [hfilt]
    simp [hc0]
  | succ m ih =>
    -- Partition sequences `x : Fin (m + 1) → Fin k` by their last value `x (Fin.last m) = 2 * i0 + j0`!
    let S := Finset.univ.filter (fun x : Fin (m + 1) → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = c)
    let dec : Fin h → Fin 2 → (Fin h → Fin 2 → ℕ) := fun i0 j0 i j =>
      if i = i0 ∧ j = j0 then c i j - 1 else c i j
    have hh_pos : 0 < h := by
      by_contra hh0
      have : h = 0 := by omega
      subst this; simp at hsum
    have hcard_split : S.card = ∑ i0 : Fin h, ∑ j0 : Fin 2,
        (S.filter (fun x => (x (Fin.last m)).1 = 2 * i0.1 + j0.1)).card := by
      rw [← Fintype.sum_prod_type']
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun x : Fin (m + 1) → Fin k =>
          if hx : (x (Fin.last m)).1 < 2 * h then
            (⟨(x (Fin.last m)).1 / 2, by omega⟩, ⟨(x (Fin.last m)).1 % 2, Nat.mod_lt _ (by norm_num)⟩)
          else (⟨0, hh_pos⟩, ⟨0, by norm_num⟩))
        (t := (Finset.univ : Finset (Fin h × Fin 2)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ⟨i0, j0⟩ _ => ?_
      congr 1
      ext x; simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hx, hhist⟩, hpair⟩
        have hlt := hx (Fin.last m)
        have h1 := congrArg (fun p : Fin h × Fin 2 => p.1.1) hpair
        have h2 := congrArg (fun p : Fin h × Fin 2 => p.2.1) hpair
        simp only [dite_eq_left hlt] at h1 h2
        have hj0 : j0.1 < 2 := j0.2
        exact ⟨⟨hx, hhist⟩, by omega⟩
      · rintro ⟨⟨hx, hhist⟩, heq⟩
        have hlt := hx (Fin.last m)
        refine ⟨⟨hx, hhist⟩, ?_⟩
        rw [dite_eq_left hlt]
        have hj0 : j0.1 < 2 := j0.2
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    -- For each `(i0, j0)`:
    -- If `c i0 j0 = 0`, the fiber is empty (`card = 0`).
    -- If `c i0 j0 ≥ 1`, the fiber bijects with `Fin m → Fin k` having histogram `dec i0 j0`.
    have hfib_card : ∀ (i0 : Fin h) (j0 : Fin 2),
        (S.filter (fun x => (x (Fin.last m)).1 = 2 * i0.1 + j0.1)).card *
          (∏ i : Fin h, (c i 0).factorial * (c i 1).factorial) =
        c i0 j0 * m.factorial := by
      intro i0 j0
      by_cases hc0 : c i0 j0 = 0
      · have hemp : S.filter (fun x => (x (Fin.last m)).1 = 2 * i0.1 + j0.1) = ∅ := by
          ext x; simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          rintro ⟨_, hhist⟩ hlast
          have hmem : Fin.last m ∈ Finset.univ.filter (fun r : Fin (m + 1) => (x r).1 = 2 * i0.1 + j0.1) := by
            simp [hlast]
          have hpos : 0 < histOf x i0 j0 := Finset.card_pos.mpr ⟨Fin.last m, hmem⟩
          rw [hhist, hc0] at hpos; exact lt_irrefl 0 hpos
        rw [hemp, Finset.card_empty, hc0, zero_mul, zero_mul]
      · have hcpos : 1 ≤ c i0 j0 := Nat.one_le_iff_ne_zero.mpr hc0
        have hsum_dec : ∑ i : Fin h, (dec i0 j0 i 0 + dec i0 j0 i 1) = m := by
          have hadd : (∑ i : Fin h, (dec i0 j0 i 0 + dec i0 j0 i 1)) + 1 =
              ∑ i : Fin h, (c i 0 + c i 1) := by
            rw [← Finset.add_sum_erase Finset.univ (fun i => dec i0 j0 i 0 + dec i0 j0 i 1) (Finset.mem_univ i0),
                ← Finset.add_sum_erase Finset.univ (fun i => c i 0 + c i 1) (Finset.mem_univ i0)]
            have hrest : ∑ i ∈ Finset.univ.erase i0, (dec i0 j0 i 0 + dec i0 j0 i 1) =
                ∑ i ∈ Finset.univ.erase i0, (c i 0 + c i 1) :=
              Finset.sum_congr rfl fun i hi => by
                have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
                simp [dec, hne]
            rw [hrest]
            fin_cases j0
            · simp only [Fin.zero_eta] at hcpos ⊢
              simp [dec]; omega
            · simp only [Fin.mk_one] at hcpos ⊢
              simp [dec]; omega
          omega
        have hbij : (S.filter (fun x => (x (Fin.last m)).1 = 2 * i0.1 + j0.1)).card =
            (Finset.univ.filter (fun x' : Fin m → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = dec i0 j0)).card := by
          refine Finset.card_bij (fun x _ => fun r : Fin m => x r.castSucc) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hx ⊢
            rcases hx with ⟨⟨hbound, hhist⟩, hlast⟩
            refine ⟨fun r => hbound r.castSucc, ?_⟩
            funext i j
            have hcard_step : histOf x i j =
                histOf (fun r : Fin m => x r.castSucc) i j + if i = i0 ∧ j = j0 then 1 else 0 := by
              unfold histOf
              have hsplit : Finset.univ.filter (fun r : Fin (m + 1) => (x r).1 = 2 * i.1 + j.1) =
                  (Finset.univ.filter (fun r : Fin m => (x r.castSucc).1 = 2 * i.1 + j.1)).image Fin.castSucc ∪
                  if (x (Fin.last m)).1 = 2 * i.1 + j.1 then {Fin.last m} else ∅ := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  Finset.mem_image]
                by_cases hr : r = Fin.last m
                · subst hr
                  constructor
                  · intro h; right; simp [h]
                  · rintro (⟨r', _, heq⟩ | h)
                    · exact absurd heq (Fin.castSucc_ne_last r')
                    · split_ifs at h with h1
                      · exact h1
                      · simp at h
                · have hlt : r.1 < m := by have := r.2; have : r.1 ≠ m := fun h' => hr (Fin.ext h'); omega
                  constructor
                  · intro h; left; exact ⟨⟨r.1, hlt⟩, h, Fin.ext rfl⟩
                  · rintro (⟨r', hr', rfl⟩ | h)
                    · exact hr'
                    · split_ifs at h with h1
                      · exact absurd (Finset.mem_singleton.mp h) hr
                      · simp at h
              rw [hsplit, Finset.card_union_of_disjoint]
              · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
                congr 1
                have hiff : (x (Fin.last m)).1 = 2 * i.1 + j.1 ↔ i = i0 ∧ j = j0 := by
                  rw [hlast]; constructor
                  · intro h; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
                  · rintro ⟨rfl, rfl⟩; rfl
                by_cases hcond : i = i0 ∧ j = j0
                · simp [hcond, hiff.mpr hcond]
                · simp [hcond, (not_iff_not.mpr hiff).mpr hcond]
              · rw [Finset.disjoint_left]
                intro r hr1 hr2
                rcases Finset.mem_image.mp hr1 with ⟨r', _, rfl⟩
                split_ifs at hr2 with h1
                · exact Fin.castSucc_ne_last r' (Finset.mem_singleton.mp hr2)
                · simp at hr2
            rw [hhist] at hcard_step
            have hstep := hcard_step
            simp only [dec]
            split_ifs at hstep ⊢ <;> omega
          · intro x1 hx1 x2 hx2 heq
            simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hx1 hx2
            funext r
            by_cases hr : r = Fin.last m
            · subst hr; exact Fin.ext (by rw [hx1.2, hx2.2])
            · have hlt : r.1 < m := by have := r.2; have : r.1 ≠ m := fun h' => hr (Fin.ext h'); omega
              exact congrFun heq ⟨r.1, hlt⟩
          · intro x' hx'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
            let x : Fin (m + 1) → Fin k := fun r =>
              if hr : r.1 < m then x' ⟨r.1, hr⟩ else ⟨2 * i0.1 + j0.1, by have := i0.2; have := j0.2; omega⟩
            refine ⟨x, ?_, ?_⟩
            · simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
              have hlast : (x (Fin.last m)).1 = 2 * i0.1 + j0.1 := by simp [x, Fin.last]
              refine ⟨⟨fun r => by
                simp only [x]; split_ifs with hr
                · exact hx'.1 ⟨r.1, hr⟩
                · dsimp only; have := i0.2; have := j0.2; omega, ?_⟩, hlast⟩
              funext i j
              have hcard_step : histOf x i j = histOf x' i j + if i = i0 ∧ j = j0 then 1 else 0 := by
                unfold histOf
                have hsplit : Finset.univ.filter (fun r : Fin (m + 1) => (x r).1 = 2 * i.1 + j.1) =
                    (Finset.univ.filter (fun r : Fin m => (x' r).1 = 2 * i.1 + j.1)).image Fin.castSucc ∪
                    if (x (Fin.last m)).1 = 2 * i.1 + j.1 then {Fin.last m} else ∅ := by
                  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                    Finset.mem_image]
                  by_cases hr : r = Fin.last m
                  · subst hr; constructor
                    · intro h; right; simp [h]
                    · rintro (⟨r', _, heq⟩ | h)
                      · exact absurd heq (Fin.castSucc_ne_last r')
                      · split_ifs at h with h1; exact h1; simp at h
                  · have hlt : r.1 < m := by have := r.2; have : r.1 ≠ m := fun h' => hr (Fin.ext h'); omega
                    have hxr : x r = x' ⟨r.1, hlt⟩ := by simp [x, hlt]
                    constructor
                    · intro h; left; exact ⟨⟨r.1, hlt⟩, by rwa [← hxr], Fin.ext rfl⟩
                    · rintro (⟨r', hr', rfl⟩ | h)
                      · simpa [x, r'.2] using hr'
                      · split_ifs at h with h1
                        · exact absurd (Finset.mem_singleton.mp h) hr
                        · simp at h
                rw [hsplit, Finset.card_union_of_disjoint]
                · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
                  congr 1
                  have hiff : (x (Fin.last m)).1 = 2 * i.1 + j.1 ↔ i = i0 ∧ j = j0 := by
                    rw [hlast]; constructor
                    · intro h; have := j.2; have := j0.2; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
                    · rintro ⟨rfl, rfl⟩; rfl
                  by_cases hcond : i = i0 ∧ j = j0
                  · simp [hcond, hiff.mpr hcond]
                  · simp [hcond, (not_iff_not.mpr hiff).mpr hcond]
                · rw [Finset.disjoint_left]
                  intro r hr1 hr2
                  rcases Finset.mem_image.mp hr1 with ⟨r', _, rfl⟩
                  split_ifs at hr2 with h1
                  · exact Fin.castSucc_ne_last r' (Finset.mem_singleton.mp hr2)
                  · simp at hr2
              rw [hcard_step, hx'.2]
              simp only [dec]
              split_ifs with hcond
              · rcases hcond with ⟨rfl, rfl⟩; omega
              · omega
            · funext r; simp [x, r.2]
        have hfac_rel : (∏ i : Fin h, (c i 0).factorial * (c i 1).factorial) =
            c i0 j0 * (∏ i : Fin h, (dec i0 j0 i 0).factorial * (dec i0 j0 i 1).factorial) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => (c i 0).factorial * (c i 1).factorial) (Finset.mem_univ i0),
              ← Finset.mul_prod_erase Finset.univ (fun i => (dec i0 j0 i 0).factorial * (dec i0 j0 i 1).factorial) (Finset.mem_univ i0)]
          have hrest : ∏ i ∈ Finset.univ.erase i0, (dec i0 j0 i 0).factorial * (dec i0 j0 i 1).factorial =
              ∏ i ∈ Finset.univ.erase i0, (c i 0).factorial * (c i 1).factorial :=
            Finset.prod_congr rfl fun i hi => by
              have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
              simp [dec, hne]
          rw [hrest]
          have hstep_fac : (c i0 j0).factorial = c i0 j0 * (c i0 j0 - 1).factorial := by
            cases hval : c i0 j0 with
            | zero => omega
            | succ d => simp [Nat.factorial_succ]
          fin_cases j0
          · simp only [Fin.zero_eta] at hstep_fac ⊢
            have h01 : ¬ ((1 : Fin 2) = 0) := by decide
            simp only [dec, and_true, ↓reduceIte, h01, and_false]
            calc (c i0 0).factorial * (c i0 1).factorial * _
              = (c i0 0 * (c i0 0 - 1).factorial) * (c i0 1).factorial * _ := by rw [← hstep_fac]
              _ = _ := by ring
          · simp only [Fin.mk_one] at hstep_fac ⊢
            have h01 : ¬ ((0 : Fin 2) = 1) := by decide
            simp only [dec, and_true, ↓reduceIte, h01, and_false]
            calc (c i0 0).factorial * (c i0 1).factorial * _
              = (c i0 0).factorial * (c i0 1 * (c i0 1 - 1).factorial) * _ := by rw [← hstep_fac]
              _ = _ := by ring
        rw [hbij, hfac_rel]
        have hih := ih (dec i0 j0) hsum_dec
        calc
          _ = c i0 j0 * ((Finset.univ.filter (fun x' : Fin m → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = dec i0 j0)).card *
                ∏ i : Fin h, (dec i0 j0 i 0).factorial * (dec i0 j0 i 1).factorial) := by ring
          _ = c i0 j0 * m.factorial := by rw [hih]
    -- Wait: handle `h = 0` impossible since `∑ i : Fin 0, ... = m + 1`
    have hh_pos : 0 < h := by
      by_contra hh0
      have : h = 0 := by omega
      subst this; simp at hsum
    rw [hcard_split, Finset.sum_mul]
    have hsum_eq : ∑ i0 : Fin h, (∑ j0 : Fin 2, (S.filter (fun x => (x (Fin.last m)).1 = 2 * i0.1 + j0.1)).card) *
        (∏ i : Fin h, (c i 0).factorial * (c i 1).factorial) =
        ∑ i0 : Fin h, (c i0 0 + c i0 1) * m.factorial := by
      refine Finset.sum_congr rfl fun i0 _ => ?_
      rw [Finset.sum_mul, Fin.sum_univ_two, hfib_card i0 0, hfib_card i0 1]
      ring
    rw [hsum_eq, ← Finset.sum_mul, hsum, Nat.factorial_succ]

/-! ### Pair-block common-mass Poisson mixture and Theorem 4 -/

/-- Single-pair mixture laws `π_0` and `π_1` on `Fin 4 → ℕ`. -/
noncomputable def pairMix0 (ρ u α : ℝ) (y : Fin 4 → ℕ) : ℝ :=
  ρ * heavyPois4 y + (1 - ρ) * Gv u α y

noncomputable def pairMix1 (ρ u α : ℝ) (y : Fin 4 → ℕ) : ℝ :=
  ρ * heavyPois4 y + (1 - ρ) * Gw u α y

lemma hasSum_pairMix0 {ρ u α : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HasSum (pairMix0 ρ u α) 1 := by
  have hH : HasSum heavyPois4 1 := hasSum_pois4 (fun _ => by norm_num)
  have hvp : HasSum (pois4 (fun r => u * (1 + α * vecV r))) 1 :=
    hasSum_pois4 (fun r => by fin_cases r <;> simp [vecV] <;> nlinarith)
  have hvm : HasSum (pois4 (fun r => u * (1 - α * vecV r))) 1 :=
    hasSum_pois4 (fun r => by fin_cases r <;> simp [vecV] <;> nlinarith)
  have hGv : HasSum (Gv u α) 1 := by
    have h1 := (hvp.add hvm).mul_left (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * (1 + 1) = 1 := by norm_num
    rw [hval] at h1
    exact h1.congr_fun fun y => by unfold Gv; ring
  have h := (hH.mul_left ρ).add (hGv.mul_left (1 - ρ))
  have h1 : ρ * 1 + (1 - ρ) * 1 = 1 := by ring
  rw [h1] at h
  exact h

lemma hasSum_pairMix1 {ρ u α : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HasSum (pairMix1 ρ u α) 1 := by
  have hH : HasSum heavyPois4 1 := hasSum_pois4 (fun _ => by norm_num)
  have hwp : HasSum (pois4 (fun r => u * (1 + α * vecW r))) 1 :=
    hasSum_pois4 (fun r => by fin_cases r <;> simp [vecW] <;> nlinarith)
  have hwm : HasSum (pois4 (fun r => u * (1 - α * vecW r))) 1 :=
    hasSum_pois4 (fun r => by fin_cases r <;> simp [vecW] <;> nlinarith)
  have hGw : HasSum (Gw u α) 1 := by
    have h1 := (hwp.add hwm).mul_left (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * (1 + 1) = 1 := by norm_num
    rw [hval] at h1
    exact h1.congr_fun fun y => by unfold Gw; ring
  have h := (hH.mul_left ρ).add (hGw.mul_left (1 - ρ))
  have h1 : ρ * 1 + (1 - ρ) * 1 = 1 := by ring
  rw [h1] at h
  exact h

/-- Single-pair chi-square bound: `χ²(π_1 ‖ π_0) ≤ 282 e^4 u^4 ε^4 / ρ`. -/
lemma pairMix_kl_le {ρ u α ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1 / 1000) (hα0 : 0 < α) (hα1 : α ≤ 1) (hα2ε : α ≤ 2 * ε) :
    Summable (fun y : Fin 4 → ℕ => klTermNonneg (pairMix1 ρ u α y) (pairMix0 ρ u α y)) ∧
    klCount (pairMix1 ρ u α) (pairMix0 ρ u α) ≤ 282 * Real.exp 4 * u ^ 4 * ε ^ 4 / ρ := by
  have hp1_nn : ∀ y, 0 ≤ pairMix1 ρ u α y := fun y => by
    unfold pairMix1 Gw
    have hH := (heavyPois4_pos y).le
    have h1 := pois4_nonneg (a := fun r => u * (1 + α * vecW r)) (fun r => by fin_cases r <;> simp [vecW] <;> nlinarith) y
    have h2 := pois4_nonneg (a := fun r => u * (1 - α * vecW r)) (fun r => by fin_cases r <;> simp [vecW] <;> nlinarith) y
    nlinarith
  have hp0_pos : ∀ y, 0 < pairMix0 ρ u α y := fun y => by
    unfold pairMix0 Gv
    have hH := heavyPois4_pos y
    have h1 := pois4_nonneg (a := fun r => u * (1 + α * vecV r)) (fun r => by fin_cases r <;> simp [vecV] <;> nlinarith) y
    have h2 := pois4_nonneg (a := fun r => u * (1 - α * vecV r)) (fun r => by fin_cases r <;> simp [vecV] <;> nlinarith) y
    nlinarith
  have hchi_dom : ∀ y : Fin 4 → ℕ,
      (pairMix1 ρ u α y - pairMix0 ρ u α y) ^ 2 / pairMix0 ρ u α y ≤
      (1 / ρ) * ((Gv u α y - Gw u α y) ^ 2 / heavyPois4 y) := by
    intro y
    have hdiff : (pairMix1 ρ u α y - pairMix0 ρ u α y) ^ 2 = (1 - ρ) ^ 2 * (Gv u α y - Gw u α y) ^ 2 := by
      unfold pairMix1 pairMix0; ring
    have h1mρ : (1 - ρ) ^ 2 ≤ 1 := by nlinarith
    have hden : ρ * heavyPois4 y ≤ pairMix0 ρ u α y := by
      unfold pairMix0 Gv
      have h1 := pois4_nonneg (a := fun r => u * (1 + α * vecV r)) (fun r => by fin_cases r <;> simp [vecV] <;> nlinarith) y
      have h2 := pois4_nonneg (a := fun r => u * (1 - α * vecV r)) (fun r => by fin_cases r <;> simp [vecV] <;> nlinarith) y
      nlinarith
    rw [hdiff]
    calc
      (1 - ρ) ^ 2 * (Gv u α y - Gw u α y) ^ 2 / pairMix0 ρ u α y
        ≤ 1 * (Gv u α y - Gw u α y) ^ 2 / pairMix0 ρ u α y :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1mρ (sq_nonneg _)) (hp0_pos y).le
      _ ≤ 1 * (Gv u α y - Gw u α y) ^ 2 / (ρ * heavyPois4 y) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hρ0 (heavyPois4_pos y)) hden
      _ = (1 / ρ) * ((Gv u α y - Gw u α y) ^ 2 / heavyPois4 y) := by ring
  have hlem3 := hasSum_lemma_poisson_chi2 hu0 (by linarith) hα0 hα1
  have hchi_sum : Summable (fun y : Fin 4 → ℕ => (pairMix1 ρ u α y - pairMix0 ρ u α y) ^ 2 / pairMix0 ρ u α y) :=
    Summable.of_nonneg_of_le (fun y => div_nonneg (sq_nonneg _) (hp0_pos y).le) hchi_dom
      (hlem3.summable.mul_left (1 / ρ))
  have hkl_sum : Summable (fun y : Fin 4 → ℕ => klTermNonneg (pairMix1 ρ u α y) (pairMix0 ρ u α y)) :=
    Summable.of_nonneg_of_le
      (fun y => klTermNonneg_nonneg (hp1_nn y) (hp0_pos y).le (Or.inr (hp0_pos y)))
      (fun y => klTermNonneg_le_chi2 (hp1_nn y) (hp0_pos y))
      hchi_sum
  refine ⟨hkl_sum, ?_⟩
  have hle1 := klCount_le_chi2Count hp1_nn hp0_pos hchi_sum
  have hle2 : chi2Count (pairMix1 ρ u α) (pairMix0 ρ u α) ≤
      (1 / ρ) * (2 * Real.exp (4 * (1 - u) ^ 2) * (Real.cosh (4 * u ^ 2 * α ^ 2) - 1)) := by
    unfold chi2Count
    rw [← hlem3.tsum_eq, ← tsum_mul_left]
    exact hchi_sum.tsum_le_tsum hchi_dom (hlem3.summable.mul_left (1 / ρ))
  have hcosh := cosh_sub_one_le_sq (x := 4 * u ^ 2 * α ^ 2) (by positivity) (by
    have hu2 : u ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by nlinarith
    have hα2 : α ^ 2 ≤ 1 := by nlinarith
    nlinarith)
  have hexp : Real.exp (4 * (1 - u) ^ 2) ≤ Real.exp 4 :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hα4 : α ^ 4 ≤ 16 * ε ^ 4 := by
    have : α ^ 4 ≤ (2 * ε) ^ 4 := pow_le_pow_left₀ hα0.le hα2ε 4
    linarith
  have hbound : (1 / ρ) * (2 * Real.exp (4 * (1 - u) ^ 2) * (Real.cosh (4 * u ^ 2 * α ^ 2) - 1)) ≤
      282 * Real.exp 4 * u ^ 4 * ε ^ 4 / ρ := by
    calc
      (1 / ρ) * (2 * Real.exp (4 * (1 - u) ^ 2) * (Real.cosh (4 * u ^ 2 * α ^ 2) - 1))
        ≤ (1 / ρ) * (2 * Real.exp 4 * ((55 / 100 : ℝ) * (4 * u ^ 2 * α ^ 2) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hcosh
            (by
              rw [Real.cosh_eq]
              have hprod : Real.exp (4 * u ^ 2 * α ^ 2) * Real.exp (-(4 * u ^ 2 * α ^ 2)) = 1 := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              nlinarith [sq_nonneg (Real.exp (4 * u ^ 2 * α ^ 2) - 1), Real.exp_pos (4 * u ^ 2 * α ^ 2)])
            (by positivity)
      _ = (88 / 5 : ℝ) * Real.exp 4 * u ^ 4 * α ^ 4 / ρ := by ring
      _ ≤ (88 / 5 : ℝ) * Real.exp 4 * u ^ 4 * (16 * ε ^ 4) / ρ := by
          apply div_le_div_of_nonneg_right _ hρ0.le
          exact mul_le_mul_of_nonneg_left hα4 (by positivity)
      _ ≤ 282 * Real.exp 4 * u ^ 4 * ε ^ 4 / ρ := by
          apply div_le_div_of_nonneg_right _ hρ0.le
          have : (0 : ℝ) ≤ Real.exp 4 * u ^ 4 * ε ^ 4 := by positivity
          nlinarith
  exact le_trans (le_trans hle1 hle2) hbound

set_option maxHeartbeats 4000000 in
/-- **Theorem 4 (Centralized Overlap-Sensitive Converse)**:
    For every integer `k ≥ 2` and every `ε ∈ (0, 1)`, every valid centralized closeness tester
    uses `n > 2.4 × 10^{-6} * B(k, ε)` samples per side. -/
theorem theorem_overlap_lb_valid {k n : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hval : ValidCentral k ε n) :
    c0 * scaleB k ε < (n : ℝ) := by
  classical
  set δ : ℝ := 1 - ε
  have hδ0 : 0 < δ := sub_pos.mpr hε1
  have hδ1 : δ < 1 := by simp [δ]; linarith
  set h : ℕ := k / 2
  have hh : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  -- Define `B_h = (h^2 * δ / ε^4)^{1/3} = h^{2/3} * δ^{1/3} / ε^{4/3}`
  set Bh : ℝ := ((h : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)) / ε ^ ((4 : ℝ) / 3)
  have hBh_pos : 0 < Bh := by positivity
  -- Relate `B_h` to `B(k, ε)`: `B_h ≥ 3^{-2/3} B(k, ε)`
  have hBh_ge : (3 : ℝ) ^ (-(2 : ℝ) / 3) * scaleB k ε ≤ Bh := by
    unfold scaleB
    have hhalf := half_ge_third hk
    have hrpow : ((k : ℝ) / 3) ^ ((2 : ℝ) / 3) ≤ (h : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hhalf (by norm_num)
    rw [Real.div_rpow hk_pos.le (by norm_num : (0 : ℝ) ≤ 3)] at hrpow
    have h3inv : (3 : ℝ) ^ (-(2 : ℝ) / 3) = ((3 : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]; congr 1; ring
    rw [h3inv]
    calc
      ((3 : ℝ) ^ ((2 : ℝ) / 3))⁻¹ * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) / ε ^ ((4 : ℝ) / 3))
        = ((k : ℝ) ^ ((2 : ℝ) / 3) / (3 : ℝ) ^ ((2 : ℝ) / 3)) * δ ^ ((1 : ℝ) / 3) / ε ^ ((4 : ℝ) / 3) := by ring
      _ ≤ (h : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) / ε ^ ((4 : ℝ) / 3) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hrpow (by positivity)
  -- Helper numerical bound: `5e-6 * 3^{-2/3} > c0 = 2.4e-6`
  have hc0_lt : c0 < (5e-6 : ℝ) * (3 : ℝ) ^ (-(2 : ℝ) / 3) := by
    unfold c0
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    have h3inv : (3 : ℝ) ^ (-(2 : ℝ) / 3) = ((3 : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]; congr 1; ring
    rw [h3inv, ← div_eq_mul_inv, lt_div_iff₀ h3pos]
    -- Need `2.4e-6 * 3^{2/3} < 5e-6`, i.e., `3^{2/3} < 25/12`, i.e., `3^2 = 9 < (25/12)^3 = 15625/1728 ≈ 9.042`!
    have hcube : ((3 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 < (25 / 12 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h3lt : (3 : ℝ) ^ ((2 : ℝ) / 3) < 25 / 12 := by
      by_contra hge
      have hle : (25 / 12 : ℝ) ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) := not_lt.mp hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 25 / 12) hle 3
      linarith
    linarith
  -- **Case 1**: `B_h ≤ √h / ε^2`
  by_cases hcase1 : Bh ≤ Real.sqrt (h : ℝ) / ε ^ 2
  · have hcent := (theorem_si_comm_lb_central hk hε0 hε1 hval).2
    have h1 : c0 * scaleB k ε < (1 / 24 : ℝ) * Bh := by
      have hscaleB_pos : 0 < scaleB k ε := by unfold scaleB; positivity
      have h24 : c0 < (1 / 24 : ℝ) * (3 : ℝ) ^ (-(2 : ℝ) / 3) := by
        have : (0 : ℝ) < (3 : ℝ) ^ (-(2 : ℝ) / 3) := by positivity
        linarith [hc0_lt]
      calc
        c0 * scaleB k ε < ((1 / 24 : ℝ) * (3 : ℝ) ^ (-(2 : ℝ) / 3)) * scaleB k ε :=
          mul_lt_mul_of_pos_right h24 hscaleB_pos
        _ = (1 / 24 : ℝ) * ((3 : ℝ) ^ (-(2 : ℝ) / 3) * scaleB k ε) := by ring
        _ ≤ (1 / 24 : ℝ) * Bh := mul_le_mul_of_nonneg_left hBh_ge (by norm_num)
    have h2 : (1 / 24 : ℝ) * Bh ≤ Real.sqrt (h : ℝ) / (24 * ε ^ 2) := by
      have : Real.sqrt (h : ℝ) / (24 * ε ^ 2) = (1 / 24 : ℝ) * (Real.sqrt (h : ℝ) / ε ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hcase1 (by norm_num)
    linarith
  · -- **Case 2**: `B_h > √h / ε^2`
    have hBh_gt : Real.sqrt (h : ℝ) / ε ^ 2 < Bh := lt_of_not_ge hcase1
    -- Raising both sides to the 6th power gives `h * ε^4 * δ^2 > 1`
    have h6 : 1 < (h : ℝ) * ε ^ 4 * δ ^ 2 := by
      have hpow6 : (Real.sqrt (h : ℝ) / ε ^ 2) ^ 6 < Bh ^ 6 :=
        pow_lt_pow_left₀ hBh_gt (by positivity) (by norm_num)
      have hlhs6 : (Real.sqrt (h : ℝ) / ε ^ 2) ^ 6 = (h : ℝ) ^ 3 / ε ^ 12 := by
        rw [div_pow]
        have hsq : Real.sqrt (h : ℝ) ^ 6 = (h : ℝ) ^ 3 := by
          calc Real.sqrt (h : ℝ) ^ 6 = (Real.sqrt (h : ℝ) ^ 2) ^ 3 := by ring
            _ = (h : ℝ) ^ 3 := by rw [Real.sq_sqrt hh_pos.le]
        rw [hsq]; ring
      have hrhs6 : Bh ^ 6 = (h : ℝ) ^ 4 * δ ^ 2 / ε ^ 8 := by
        simp only [Bh, div_pow, mul_pow]
        have r1 : ((h : ℝ) ^ ((2 : ℝ) / 3)) ^ 6 = (h : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]; norm_num
        have r2 : (δ ^ ((1 : ℝ) / 3)) ^ 6 = δ ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; norm_num
        have r3 : (ε ^ ((4 : ℝ) / 3)) ^ 6 = ε ^ 8 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
        rw [r1, r2, r3]
      rw [hlhs6, hrhs6, div_lt_div_iff₀ (by positivity) (by positivity)] at hpow6
      have hfac : 0 < (h : ℝ) ^ 3 * ε ^ 8 := by positivity
      nlinarith
    -- Hence `B_h < h * δ < h`
    have hBh_lt_hδ : Bh < (h : ℝ) * δ := by
      have hcube : Bh ^ 3 < ((h : ℝ) * δ) ^ 3 := by
        have hrhs3 : Bh ^ 3 = (h : ℝ) ^ 2 * δ / ε ^ 4 := by
          simp only [Bh, div_pow, mul_pow]
          have r1 : ((h : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (h : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]; norm_num
          have r2 : (δ ^ ((1 : ℝ) / 3)) ^ 3 = δ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; norm_num
          have r3 : (ε ^ ((4 : ℝ) / 3)) ^ 3 = ε ^ 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
          rw [r1, r2, r3]
        rw [hrhs3, div_lt_iff₀ (by positivity : 0 < ε ^ 4)]
        have : 0 < (h : ℝ) ^ 2 * δ := by positivity
        nlinarith
      by_contra hge
      have := pow_le_pow_left₀ (by positivity : 0 ≤ (h : ℝ) * δ) (not_lt.mp hge) 3
      linarith
    set c : ℝ := 1 / 1000
    set t : ℝ := c * Bh
    have ht_pos : 0 < t := by positivity
    have hscaleB_pos : 0 < scaleB k ε := by unfold scaleB; positivity
    have ht_div_200 : c0 * scaleB k ε < t / 200 := by
      have h1 : t / 200 = (5e-6 : ℝ) * Bh := by simp only [t, c]; ring
      rw [h1]
      calc
        c0 * scaleB k ε < ((5e-6 : ℝ) * (3 : ℝ) ^ (-(2 : ℝ) / 3)) * scaleB k ε :=
          mul_lt_mul_of_pos_right hc0_lt hscaleB_pos
        _ = (5e-6 : ℝ) * ((3 : ℝ) ^ (-(2 : ℝ) / 3) * scaleB k ε) := by ring
        _ ≤ (5e-6 : ℝ) * Bh := mul_le_mul_of_nonneg_left hBh_ge (by norm_num)
    -- Subcase 2a: `t < 200`
    by_cases ht200 : t < 200
    · have hn1 : 1 ≤ n := by
        rcases hval.toValidSI with ⟨Y, hFin, _, π, hvalid⟩
        exact validSI_pos_n hk hε0 hε1 π hvalid (L_max := k)
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    · -- Subcase 2b: `t ≥ 200`; prove `⌊t⌋₊ < n`, whence `t / 200 < n`.
      have ht_ge : 200 ≤ t := not_lt.mp ht200
      suffices hfloor : (⌊t⌋₊ : ℝ) < (n : ℝ) by
        have hfl_gt : t - 1 < (⌊t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one t]
        linarith
      -- Suppose for contradiction `n ≤ ⌊t⌋₊`.
      by_contra hle_n
      have hn_le_fl : n ≤ ⌊t⌋₊ := by
        have : (n : ℝ) ≤ (⌊t⌋₊ : ℝ) := not_lt.mp hle_n
        exact_mod_cast this
      have hn_le_t : (n : ℝ) ≤ t := le_trans (by exact_mod_cast hn_le_fl) (Nat.floor_le ht_pos.le)
      -- Setup pair-block mixture parameters
      set u : ℝ := t / (h : ℝ)
      have hu0 : 0 < u := by positivity
      have hu_lt_cδ : u < c * δ := by
        simp only [u, t]
        rw [div_lt_iff₀ hh_pos]
        have : c * Bh < c * ((h : ℝ) * δ) := mul_lt_mul_of_pos_left hBh_lt_hδ (by norm_num)
        linarith
      have hu_lt_c : u < 1 / 1000 := by
        have hc1 : c * 1 = 1 / 1000 := by simp [c]
        have h1 : c * δ < c * 1 := mul_lt_mul_of_pos_left hδ1 (by norm_num)
        exact lt_trans hu_lt_cδ (hc1 ▸ h1)
      set ρ : ℝ := δ * u / 1000
      have hρ0 : 0 < ρ := by positivity
      have hρ1 : ρ < 1 := by simp only [ρ]; nlinarith
      set α : ℝ := min (2 * ε) 1
      have hα0 : 0 < α := lt_min (by linarith) (by norm_num)
      have hα1 : α ≤ 1 := min_le_right _ _
      have hα2ε : α ≤ 2 * ε := min_le_left _ _
      -- Define product mixtures `Π_0` and `Π_1` on `Ω := Fin h → Fin 4 → ℕ`
      let mixP0 : (Fin h → Fin 4 → ℕ) → ℝ := fun y => ∏ i : Fin h, pairMix0 ρ u α (y i)
      let mixP1 : (Fin h → Fin 4 → ℕ) → ℝ := fun y => ∏ i : Fin h, pairMix1 ρ u α (y i)
      -- Step A: Upper bound `TV(Π_1, Π_0) < 1/4` via tensorized KL + Lemma 3 + Pinsker
      have hp0_has := hasSum_pairMix0 hρ0.le hρ1.le hu0 (by linarith) hα0 hα1
      have hp1_has := hasSum_pairMix1 hρ0.le hρ1.le hu0 (by linarith) hα0 hα1
      have hp1_nn : ∀ y, 0 ≤ pairMix1 ρ u α y := fun y => by
        unfold pairMix1 Gw
        have hH := (heavyPois4_pos y).le
        have h1 := pois4_nonneg (a := fun r => u * (1 + α * vecW r)) (fun r => by fin_cases r <;> simp [vecW] <;> nlinarith) y
        have h2 := pois4_nonneg (a := fun r => u * (1 - α * vecW r)) (fun r => by fin_cases r <;> simp [vecW] <;> nlinarith) y
        nlinarith
      have hp0_pos : ∀ y, 0 < pairMix0 ρ u α y := fun y => by
        unfold pairMix0 Gv
        have hH := heavyPois4_pos y
        have h1 := pois4_nonneg (a := fun r => u * (1 + α * vecV r)) (fun r => by fin_cases r <;> simp [vecV] <;> nlinarith) y
        have h2 := pois4_nonneg (a := fun r => u * (1 - α * vecV r)) (fun r => by fin_cases r <;> simp [vecV] <;> nlinarith) y
        nlinarith
      have ⟨hpair_sum, hpair_kl⟩ := pairMix_kl_le hρ0 hρ1.le hu0 hu_lt_c hα0 hα1 hα2ε
      have ⟨hmixP1_has, hmixP0_has, hmixP_klsum, hmixP_kl_eq⟩ :=
        klCount_prod_pow h hp1_nn hp0_pos hp1_has hp0_has hpair_sum
      have hmixP_kl_lt : klCount mixP1 mixP0 < 1 / 8 := by
        have h1 : klCount mixP1 mixP0 ≤ (h : ℝ) * (282 * Real.exp 4 * u ^ 4 * ε ^ 4 / ρ) := by
          rw [hmixP_kl_eq]
          exact mul_le_mul_of_nonneg_left hpair_kl hh_pos.le
        have h2 : (h : ℝ) * (282 * Real.exp 4 * u ^ 4 * ε ^ 4 / ρ) =
            282000 * Real.exp 4 * c ^ 3 := by
          have hBh3 : Bh ^ 3 = (h : ℝ) ^ 2 * δ / ε ^ 4 := by
            simp only [Bh, div_pow, mul_pow]
            have r1 : ((h : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (h : ℝ) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]; norm_num
            have r2 : (δ ^ ((1 : ℝ) / 3)) ^ 3 = δ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; norm_num
            have r3 : (ε ^ ((4 : ℝ) / 3)) ^ 3 = ε ^ 4 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
            rw [r1, r2, r3]
          simp only [ρ, u, t]
          have hBh3' : c ^ 3 * Bh ^ 3 * ε ^ 4 / ((h : ℝ) ^ 2 * δ) = c ^ 3 := by
            rw [hBh3]; field_simp [hh_pos.ne', hδ0.ne', hε0.ne']
          calc
            (h : ℝ) * (282 * Real.exp 4 * (c * Bh / (h : ℝ)) ^ 4 * ε ^ 4 / (δ * (c * Bh / (h : ℝ)) / 1000))
              = 282000 * Real.exp 4 * (c ^ 3 * Bh ^ 3 * ε ^ 4 / ((h : ℝ) ^ 2 * δ)) := by
                field_simp [hh_pos.ne', hδ0.ne', hBh_pos.ne']; ring
            _ = 282000 * Real.exp 4 * c ^ 3 := by rw [hBh3']
        have hexp4 : Real.exp 4 < 55 := by
          have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [h4]
          calc Real.exp 1 ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
            _ < 55 := by norm_num
        have h3 : 282000 * Real.exp 4 * c ^ 3 < 1 / 8 := by
          simp only [c]; nlinarith
        linarith
      have hmixP1_nn : ∀ y, 0 ≤ mixP1 y := fun y => Finset.prod_nonneg fun i _ => hp1_nn (y i)
      have hmixP0_pos : ∀ y, 0 < mixP0 y := fun y => Finset.prod_pos fun i _ => hp0_pos (y i)
      have hpin := pinsker_count hmixP1_nn hmixP0_pos hmixP1_has hmixP0_has hmixP_klsum
      have htv_lt : (1 / 2 : ℝ) * ∑' y : Fin h → Fin 4 → ℕ, |mixP1 y - mixP0 y| < 1 / 4 := by
        have hnn : 0 ≤ (1 / 2 : ℝ) * ∑' y : Fin h → Fin 4 → ℕ, |mixP1 y - mixP0 y| :=
          mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)
        nlinarith [hpin, hmixP_kl_lt]
      -- Step B: Lower bound `TV(Π_1, Π_0) > 1/4` by simulating the valid centralized tester `π`
      rcases hval with ⟨π, hvalid⟩
      -- Average `π` over public randomness `u : π.U` to get `φ : (Fin n → Fin k) → (Fin n → Fin k) → ℝ` in `[0, 1]`
      have hmu_sum : HasSum (fun u0 : π.U => (π.μ u0).toReal) 1 := by
        have hs := ENNReal.summable_toReal (by rw [π.μ.tsum_coe]; exact ENNReal.one_ne_top)
        rw [← ENNReal.toReal_one, ← π.μ.tsum_coe, ENNReal.tsum_toReal_eq (fun u0 => π.μ.apply_ne_top u0)]
        exact hs.hasSum
      let φ : (Fin n → Fin k) → (Fin n → Fin k) → ℝ := fun x y =>
        ∑' u0 : π.U, (π.μ u0).toReal * if (π.prot u0).decide x y then (1 : ℝ) else 0
      have hφ_nn : ∀ x y, 0 ≤ φ x y := fun x y =>
        tsum_nonneg fun u0 => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      have hφ_le1 : ∀ x y, φ x y ≤ 1 := fun x y => by
        have hsum : Summable (fun u0 : π.U => (π.μ u0).toReal * if (π.prot u0).decide x y then (1 : ℝ) else 0) :=
          Summable.of_nonneg_of_le (fun u0 => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
            (fun u0 => by split_ifs <;> simp [ENNReal.toReal_nonneg]) hmu_sum.summable
        calc
          φ x y ≤ ∑' u0 : π.U, (π.μ u0).toReal :=
            hsum.tsum_le_tsum (fun u0 => by split_ifs <;> simp [ENNReal.toReal_nonneg]) hmu_sum.summable
          _ = 1 := hmu_sum.tsum_eq
      have hacc_eq : ∀ P Q : Dist k,
          π.acceptProb P Q = ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k, prodProb P x * prodProb Q y * φ x y := by
        intro P Q
        unfold CentralProtocol.acceptProb DetCentralProtocol.acceptProb
        have hsum_term : ∀ x y, Summable (fun u0 : π.U =>
            (π.μ u0).toReal * (prodProb P x * prodProb Q y * if (π.prot u0).decide x y then (1 : ℝ) else 0)) := by
          intro x y
          refine Summable.of_nonneg_of_le
            (fun u0 => mul_nonneg ENNReal.toReal_nonneg
              (mul_nonneg (mul_nonneg (prodProb_nonneg P x) (prodProb_nonneg Q y)) (by split_ifs <;> norm_num)))
            (fun u0 => ?_) (hmu_sum.summable.mul_right (prodProb P x * prodProb Q y))
          have h1 : (if (π.prot u0).decide x y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
          have h2 : 0 ≤ prodProb P x * prodProb Q y := mul_nonneg (prodProb_nonneg P x) (prodProb_nonneg Q y)
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h2 h1) ENNReal.toReal_nonneg
        have hrew : (fun u0 : π.U => (π.μ u0).toReal *
              ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k,
                prodProb P x * prodProb Q y * if (π.prot u0).decide x y then (1 : ℝ) else 0) =
            (fun u0 => ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k,
              (π.μ u0).toReal * (prodProb P x * prodProb Q y * if (π.prot u0).decide x y then (1 : ℝ) else 0)) := by
          funext u0; simp_rw [Finset.mul_sum]
        rw [hrew, Summable.tsum_finsetSum (fun x _ => summable_sum (fun y _ => hsum_term x y))]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Summable.tsum_finsetSum (fun y _ => hsum_term x y)]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [φ, ← tsum_mul_left]
        congr 1; funext u0; ring
      -- Construct the shuffled test `ψ : (Fin h → Fin 4 → ℕ) → ℝ` in `[0, 1]`
      let NP : (Fin h → Fin 4 → ℕ) → ℕ := fun y => ∑ i : Fin h, (y i 0 + y i 1)
      let NQ : (Fin h → Fin 4 → ℕ) → ℕ := fun y => ∑ i : Fin h, (y i 2 + y i 3)
      let histP : (Fin h → Fin 4 → ℕ) → Fin h → Fin 2 → ℕ := fun y i j =>
        if j = 0 then y i 0 else y i 1
      let histQ : (Fin h → Fin 4 → ℕ) → Fin h → Fin 2 → ℕ := fun y i j =>
        if j = 0 then y i 2 else y i 3
      let ψ : (Fin h → Fin 4 → ℕ) → ℝ := fun y =>
        if hok : n ≤ NP y ∧ n ≤ NQ y then
          let SP := Finset.univ.filter (fun x : Fin (NP y) → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y)
          let SQ := Finset.univ.filter (fun x : Fin (NQ y) → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histQ y)
          (∑ x ∈ SP, ∑ x' ∈ SQ,
            φ (fun r : Fin n => x ⟨r.1, lt_of_lt_of_le r.2 hok.1⟩)
              (fun r : Fin n => x' ⟨r.1, lt_of_lt_of_le r.2 hok.2⟩)) / ((SP.card : ℝ) * (SQ.card : ℝ))
        else 1
      have hψ_nn : ∀ y, 0 ≤ ψ y := fun y => by
        simp only [ψ]; split_ifs with hok
        · apply div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ => hφ_nn _ _)
          positivity
        · norm_num
      have hψ_le1 : ∀ y, ψ y ≤ 1 := fun y => by
        simp only [ψ]; split_ifs with hok
        · set SP := Finset.univ.filter (fun x : Fin (NP y) → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y)
          set SQ := Finset.univ.filter (fun x : Fin (NQ y) → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histQ y)
          have hSP_pos : 0 < (SP.card : ℝ) := by
            have h1 := card_histOf_eq (k := k) (h := h) (m := NP y) (by omega) (histP y) (by simp [NP, histP])
            have hfac_pos : (0 : ℝ) < ((NP y).factorial : ℝ) := by positivity
            have hprod_pos : (0 : ℝ) < ∏ i : Fin h, ((histP y i 0).factorial : ℝ) * ((histP y i 1).factorial : ℝ) :=
              Finset.prod_pos fun i _ => by positivity
            nlinarith
          have hSQ_pos : 0 < (SQ.card : ℝ) := by
            have h1 := card_histOf_eq (k := k) (h := h) (m := NQ y) (by omega) (histQ y) (by simp [NQ, histQ])
            have hfac_pos : (0 : ℝ) < ((NQ y).factorial : ℝ) := by positivity
            have hprod_pos : (0 : ℝ) < ∏ i : Fin h, ((histQ y i 0).factorial : ℝ) * ((histQ y i 1).factorial : ℝ) :=
              Finset.prod_pos fun i _ => by positivity
            nlinarith
          rw [div_le_one (mul_pos hSP_pos hSQ_pos)]
          calc
            _ ≤ ∑ _x ∈ SP, ∑ _x' ∈ SQ, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => hφ_le1 _ _
            _ = (SP.card : ℝ) * (SQ.card : ℝ) := by simp [nsmul_eq_mul]
        · exact le_rfl
      -- Now evaluate `∑' y, poisProd(2t p, 2t q; y) * ψ y` for ANY deterministic realization `(heavy, z)`!
      -- Parameterize a realization by `ω : Fin h → Bool × Bool` (heavy flag, sign `z_i`), with prior weight
      -- `w(ω) = ∏ i, (if (ω i).1 then ρ else 1 - ρ) * (1 / 2)`!
      let priorW : (Fin h → Bool × Bool) → ℝ := fun ω =>
        ∏ i : Fin h, ((if (ω i).1 then ρ else 1 - ρ) * (1 / 2 : ℝ))
      have hprior_nn : ∀ ω, 0 ≤ priorW ω := fun ω =>
        Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
      have hprior_sum : ∑ ω : Fin h → Bool × Bool, priorW ω = 1 := by
        unfold priorW
        rw [← Fintype.prod_sum (fun (_ : Fin h) (b : Bool × Bool) => (if b.1 then ρ else 1 - ρ) * (1 / 2 : ℝ))]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [Fintype.sum_prod_type]
        simp; ring
      -- For a realization `ω` and hypothesis `b : Bool` (`false` = H0, `true` = H1),
      -- define the 4-coordinate Poisson mean vector on pair `i`:
      let pairMean : Bool → Bool × Bool → Fin 4 → ℝ := fun b cfg =>
        if cfg.1 then fun _ => 1
        else fun r => u * (1 + (if cfg.2 then α else -α) * (if b then vecW r else vecV r))
      have hpairMean_nn : ∀ b cfg r, 0 ≤ pairMean b cfg r := by
        intro b cfg r; unfold pairMean; split_ifs with h1 h2 h3
        · norm_num
        · fin_cases r <;> simp [vecW] <;> nlinarith only [hu0, hα0, hα1]
        · fin_cases r <;> simp [vecV] <;> nlinarith only [hu0, hα0, hα1]
        · fin_cases r <;> simp [vecW] <;> nlinarith only [hu0, hα0, hα1]
        · fin_cases r <;> simp [vecV] <;> nlinarith only [hu0, hα0, hα1]
      -- Express `Π_0` and `Π_1` as finite mixtures over `ω`!
      have hmixP_mix : ∀ (b : Bool) (y : Fin h → Fin 4 → ℕ),
          (if b then mixP1 y else mixP0 y) =
          ∑ ω : Fin h → Bool × Bool, priorW ω * ∏ i : Fin h, pois4 (pairMean b (ω i)) (y i) := by
        intro b y
        simp_rw [priorW, ← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum (fun (_ : Fin h) (cfg : Bool × Bool) => ((if cfg.1 then ρ else 1 - ρ) * (1 / 2 : ℝ)) * pois4 (pairMean b cfg) (y _))]
        have hfac : ∀ i : Fin h,
            (∑ cfg : Bool × Bool, ((if cfg.1 then ρ else 1 - ρ) * (1 / 2 : ℝ)) * pois4 (pairMean b cfg) (y i)) =
            if b then pairMix1 ρ u α (y i) else pairMix0 ρ u α (y i) := by
          intro i
          rw [Fintype.sum_prod_type]
          cases b <;> simp only [Fintype.sum_bool, pairMean, Bool.false_eq_true, ↓reduceIte,
            pairMix0, pairMix1, Gv, Gw, heavyPois4]
          · have h1 : (fun r => u * (1 + -α * vecV r)) = (fun r => u * (1 - α * vecV r)) := by
              funext r; ring
            rw [h1]; ring
          · have h1 : (fun r => u * (1 + -α * vecW r)) = (fun r => u * (1 - α * vecW r)) := by
              funext r; ring
            rw [h1]; ring
        simp_rw [hfac]
        cases b <;> simp [mixP0, mixP1]
      -- For each realization `ω`, define heavy count `J ω`, total mass `L ω ≥ 1`, and normalized `P̃ ω, Q̃ b ω : Dist k`
      let J : (Fin h → Bool × Bool) → ℕ := fun ω => (Finset.univ.filter (fun i : Fin h => (ω i).1 = true)).card
      let Lval : (Fin h → Bool × Bool) → ℝ := fun ω => 1 - (J ω : ℝ) / (h : ℝ) + (J ω : ℝ) / t
      have hL_ge1 : ∀ ω, 1 ≤ Lval ω := fun ω => by
        unfold Lval
        have ht_lt_h : t < (h : ℝ) := by
          have h1 : t < c * ((h : ℝ) * δ) := mul_lt_mul_of_pos_left hBh_lt_hδ (by norm_num)
          have hc : c = 1 / 1000 := rfl
          have h2 : c * ((h : ℝ) * δ) < (h : ℝ) := by rw [hc]; nlinarith only [hδ1, hh_pos]
          exact lt_trans h1 h2
        have hJ_nn : (0 : ℝ) ≤ (J ω : ℝ) := Nat.cast_nonneg _
        have hdiv : (J ω : ℝ) / (h : ℝ) ≤ (J ω : ℝ) / t := by
          by_cases hJ0 : (J ω : ℝ) = 0
          · simp [hJ0]
          · exact (div_le_div_of_nonneg_left hJ_nn ht_pos ht_lt_h.le)
        linarith only [hdiv]
      -- Define normalized distributions `Ptilde ω` and `Qtilde b ω` on `Fin k`
      let Ptilde : (Fin h → Bool × Bool) → Dist k := fun ω =>
        { prob := fun x =>
            if hx : x.1 < 2 * h then
              let i : Fin h := ⟨x.1 / 2, by omega⟩
              pairMean false (ω i) (if x.1 % 2 = 0 then 0 else 1) / (2 * t * Lval ω)
            else 0
          nonneg := fun x => by
            by_cases hx : x.1 < 2 * h
            · rw [dite_eq_left hx]
              exact div_nonneg (hpairMean_nn false _ _) (by have := hL_ge1 ω; positivity)
            · rw [dite_eq_right hx]
          sum_eq_one := by
            have hLpos : 0 < Lval ω := lt_of_lt_of_le (by norm_num) (hL_ge1 ω)
            have hsplit : ∑ x : Fin k, (if hx : x.1 < 2 * h then
                pairMean false (ω ⟨x.1 / 2, by omega⟩) (if x.1 % 2 = 0 then 0 else 1) / (2 * t * Lval ω) else 0) =
                ∑ i : Fin h, (pairMean false (ω i) 0 + pairMean false (ω i) 1) / (2 * t * Lval ω) := by
              have hfilt0 : ∑ x : Fin k, (if hx : x.1 < 2 * h then
                  pairMean false (ω ⟨x.1 / 2, by omega⟩) (if x.1 % 2 = 0 then 0 else 1) / (2 * t * Lval ω) else 0) =
                  ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < 2 * h),
                    (if hx : x.1 < 2 * h then
                      pairMean false (ω ⟨x.1 / 2, by omega⟩) (if x.1 % 2 = 0 then 0 else 1) / (2 * t * Lval ω) else 0) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun x _ => by by_cases hx : x.1 < 2 * h <;> simp [hx]
              rw [hfilt0]
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x : Fin k => x.1 < 2 * h))
                (t := (Finset.univ : Finset (Fin h)))
                (g := fun x : Fin k => if hx : x.1 < 2 * h then (⟨x.1 / 2, by omega⟩ : Fin h) else ⟨0, hh⟩)
                (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hi := i.2
              have hfib : (Finset.univ.filter (fun x : Fin k => x.1 < 2 * h)).filter
                  (fun x => (if hx : x.1 < 2 * h then (⟨x.1 / 2, by omega⟩ : Fin h) else ⟨0, hh⟩) = i) =
                  {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff]
                constructor
                · rintro ⟨hx, heq⟩; rw [dite_eq_left hx] at heq
                  have : x.1 / 2 = i.1 := by simpa [Fin.ext_iff] using heq
                  omega
                · rintro (h0 | h1)
                  · refine ⟨by omega, ?_⟩; rw [dite_eq_left (by omega)]; exact show x.1 / 2 = i.1 by omega
                  · refine ⟨by omega, ?_⟩; rw [dite_eq_left (by omega)]; exact show x.1 / 2 = i.1 by omega
              rw [hfib, Finset.sum_pair (by intro heq; simp [Fin.ext_iff] at heq)]
              have h0lt : 2 * i.1 < 2 * h := by omega
              have h1lt : 2 * i.1 + 1 < 2 * h := by omega
              have h0mod : (2 * i.1) % 2 = 0 := by omega
              have h1mod : ¬ ((2 * i.1 + 1) % 2 = 0) := by omega
              have h0div : (⟨(2 * i.1) / 2, by omega⟩ : Fin h) = i := Fin.ext (by dsimp only; omega)
              have h1div : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin h) = i := Fin.ext (by dsimp only; omega)
              simp only [h0lt, h1lt, ↓reduceDIte, h0mod, h1mod, ↓reduceIte, h0div, h1div]
              ring
            rw [hsplit, ← Finset.sum_div]
            have hnum : ∑ i : Fin h, (pairMean false (ω i) 0 + pairMean false (ω i) 1) = 2 * t * Lval ω := by
              have hterm : ∀ i : Fin h, pairMean false (ω i) 0 + pairMean false (ω i) 1 =
                  if (ω i).1 = true then 2 else 2 * u := by
                intro i; unfold pairMean; cases (ω i).1 <;> cases (ω i).2 <;> simp [vecV] <;> ring
              simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
              have hc1 : (Finset.univ.filter (fun i : Fin h => (ω i).1 = true)).card = J ω := rfl
              have hc2 : (Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true)).card = h - J ω := by
                have hadd : (Finset.univ.filter (fun i : Fin h => (ω i).1 = true)).card +
                    (Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true)).card = h := by
                  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
                  have hun : Finset.univ.filter (fun i : Fin h => (ω i).1 = true) ∪
                      Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true) = Finset.univ := by
                    ext i; simp [em]
                  rw [hun, Finset.card_univ, Fintype.card_fin]
                omega
              rw [hc1, hc2, Nat.cast_sub (Finset.card_filter_le _ _ |>.trans (by simp))]
              simp only [Lval, u]; field_simp [hh_pos.ne', ht_pos.ne']; ring
            rw [hnum, div_self (by positivity)] }
      let Qtilde : Bool → (Fin h → Bool × Bool) → Dist k := fun b ω =>
        { prob := fun x =>
            if hx : x.1 < 2 * h then
              let i : Fin h := ⟨x.1 / 2, by omega⟩
              pairMean b (ω i) (if x.1 % 2 = 0 then 2 else 3) / (2 * t * Lval ω)
            else 0
          nonneg := fun x => by
            by_cases hx : x.1 < 2 * h
            · rw [dite_eq_left hx]
              exact div_nonneg (hpairMean_nn b _ _) (by have := hL_ge1 ω; positivity)
            · rw [dite_eq_right hx]
          sum_eq_one := by
            have hLpos : 0 < Lval ω := lt_of_lt_of_le (by norm_num) (hL_ge1 ω)
            have hsplit : ∑ x : Fin k, (if hx : x.1 < 2 * h then
                pairMean b (ω ⟨x.1 / 2, by omega⟩) (if x.1 % 2 = 0 then 2 else 3) / (2 * t * Lval ω) else 0) =
                ∑ i : Fin h, (pairMean b (ω i) 2 + pairMean b (ω i) 3) / (2 * t * Lval ω) := by
              have hfilt0 : ∑ x : Fin k, (if hx : x.1 < 2 * h then
                  pairMean b (ω ⟨x.1 / 2, by omega⟩) (if x.1 % 2 = 0 then 2 else 3) / (2 * t * Lval ω) else 0) =
                  ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < 2 * h),
                    (if hx : x.1 < 2 * h then
                      pairMean b (ω ⟨x.1 / 2, by omega⟩) (if x.1 % 2 = 0 then 2 else 3) / (2 * t * Lval ω) else 0) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun x _ => by by_cases hx : x.1 < 2 * h <;> simp [hx]
              rw [hfilt0]
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x : Fin k => x.1 < 2 * h))
                (t := (Finset.univ : Finset (Fin h)))
                (g := fun x : Fin k => if hx : x.1 < 2 * h then (⟨x.1 / 2, by omega⟩ : Fin h) else ⟨0, hh⟩)
                (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hi := i.2
              have hfib : (Finset.univ.filter (fun x : Fin k => x.1 < 2 * h)).filter
                  (fun x => (if hx : x.1 < 2 * h then (⟨x.1 / 2, by omega⟩ : Fin h) else ⟨0, hh⟩) = i) =
                  {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff]
                constructor
                · rintro ⟨hx, heq⟩; rw [dite_eq_left hx] at heq
                  have : x.1 / 2 = i.1 := by simpa [Fin.ext_iff] using heq
                  omega
                · rintro (h0 | h1)
                  · refine ⟨by omega, ?_⟩; rw [dite_eq_left (by omega)]; exact show x.1 / 2 = i.1 by omega
                  · refine ⟨by omega, ?_⟩; rw [dite_eq_left (by omega)]; exact show x.1 / 2 = i.1 by omega
              rw [hfib, Finset.sum_pair (by intro heq; simp [Fin.ext_iff] at heq)]
              have h0lt : 2 * i.1 < 2 * h := by omega
              have h1lt : 2 * i.1 + 1 < 2 * h := by omega
              have h0mod : (2 * i.1) % 2 = 0 := by omega
              have h1mod : ¬ ((2 * i.1 + 1) % 2 = 0) := by omega
              have h0div : (⟨(2 * i.1) / 2, by omega⟩ : Fin h) = i := Fin.ext (by dsimp only; omega)
              have h1div : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin h) = i := Fin.ext (by dsimp only; omega)
              simp only [h0lt, h1lt, ↓reduceDIte, h0mod, h1mod, ↓reduceIte, h0div, h1div]
              ring
            rw [hsplit, ← Finset.sum_div]
            have hnum : ∑ i : Fin h, (pairMean b (ω i) 2 + pairMean b (ω i) 3) = 2 * t * Lval ω := by
              have hterm : ∀ i : Fin h, pairMean b (ω i) 2 + pairMean b (ω i) 3 =
                  if (ω i).1 = true then 2 else 2 * u := by
                intro i; unfold pairMean; cases b <;> cases (ω i).1 <;> cases (ω i).2 <;> simp [vecV, vecW] <;> ring
              simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
              have hc1 : (Finset.univ.filter (fun i : Fin h => (ω i).1 = true)).card = J ω := rfl
              have hc2 : (Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true)).card = h - J ω := by
                have hadd : (Finset.univ.filter (fun i : Fin h => (ω i).1 = true)).card +
                    (Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true)).card = h := by
                  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
                  have hun : Finset.univ.filter (fun i : Fin h => (ω i).1 = true) ∪
                      Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true) = Finset.univ := by
                    ext i; simp [em]
                  rw [hun, Finset.card_univ, Fintype.card_fin]
                omega
              rw [hc1, hc2, Nat.cast_sub (Finset.card_filter_le _ _ |>.trans (by simp))]
              simp only [Lval, u]; field_simp [hh_pos.ne', ht_pos.ne']; ring
            rw [hnum, div_self (by positivity)] }
      -- Under `H_0` (`b = false`), `Qtilde false ω = Ptilde ω` identically!
      have hH0_eq : ∀ ω, Qtilde false ω = Ptilde ω := by
        intro ω
        have hprob : (Qtilde false ω).prob = (Ptilde ω).prob := by
          funext x; simp only [Qtilde, Ptilde]
          by_cases hx : x.1 < 2 * h
          · rw [dite_eq_left hx, dite_eq_left hx]
            split_ifs
            · unfold pairMean; cases (ω ⟨x.1 / 2, by omega⟩).1 <;> cases (ω ⟨x.1 / 2, by omega⟩).2 <;> simp [vecV]
            · unfold pairMean; cases (ω ⟨x.1 / 2, by omega⟩).1 <;> cases (ω ⟨x.1 / 2, by omega⟩).2 <;> simp [vecV]
          · rw [dite_eq_right hx, dite_eq_right hx]
        cases hq : Qtilde false ω
        cases hp : Ptilde ω
        simp only [hq, hp] at hprob
        congr 1
      -- Under `H_1` (`b = true`), `tvDist (Ptilde ω) (Qtilde true ω) ≥ α * (1 - J ω / t)`
      have hH1_tv : ∀ ω, α * (1 - (J ω : ℝ) / t) ≤ tvDist (Ptilde ω) (Qtilde true ω) := by
        intro ω
        have hLpos : 0 < Lval ω := lt_of_lt_of_le (by norm_num) (hL_ge1 ω)
        unfold tvDist
        have hsplit : ∑ x : Fin k, |Ptilde ω x - Qtilde true ω x| =
            ∑ i : Fin h, (|Ptilde ω ⟨2 * i.1, by omega⟩ - Qtilde true ω ⟨2 * i.1, by omega⟩| +
                          |Ptilde ω ⟨2 * i.1 + 1, by omega⟩ - Qtilde true ω ⟨2 * i.1 + 1, by omega⟩|) := by
          have hf1 : ∑ x : Fin k, |Ptilde ω x - Qtilde true ω x| =
              ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < 2 * h), |Ptilde ω x - Qtilde true ω x| := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x.1 < 2 * h
            · simp [hx]
            · simp [Ptilde, Qtilde, hx]
          rw [hf1]
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x : Fin k => x.1 < 2 * h))
            (t := Finset.univ)
            (g := fun x : Fin k => if hx : x.1 < 2 * h then (⟨x.1 / 2, by omega⟩ : Fin h) else ⟨0, hh⟩)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hfib : (Finset.univ.filter (fun x : Fin k => x.1 < 2 * h)).filter
              (fun x => (if hx : x.1 < 2 * h then (⟨x.1 / 2, by omega⟩ : Fin h) else ⟨0, hh⟩) = i) =
              {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]
            constructor
            · rintro ⟨hx, heq⟩; rw [dite_eq_left hx] at heq
              have : x.1 / 2 = i.1 := by simpa [Fin.ext_iff] using heq
              omega
            · rintro (h0 | h1)
              · have hi := i.2; refine ⟨by omega, ?_⟩; rw [dite_eq_left (by omega)]; exact show x.1 / 2 = i.1 by omega
              · have hi := i.2; refine ⟨by omega, ?_⟩; rw [dite_eq_left (by omega)]; exact show x.1 / 2 = i.1 by omega
          rw [hfib, Finset.sum_pair (by intro heq; simp [Fin.ext_iff] at heq)]
        rw [hsplit]
        have hterm : ∀ i : Fin h,
            |Ptilde ω ⟨2 * i.1, by omega⟩ - Qtilde true ω ⟨2 * i.1, by omega⟩| +
            |Ptilde ω ⟨2 * i.1 + 1, by omega⟩ - Qtilde true ω ⟨2 * i.1 + 1, by omega⟩| =
            if (ω i).1 = true then 0 else 2 * α / ((h : ℝ) * Lval ω) := by
          intro i
          have hi := i.2
          have h0lt : 2 * i.1 < 2 * h := by omega
          have h1lt : 2 * i.1 + 1 < 2 * h := by omega
          have h0mod : (2 * i.1) % 2 = 0 := by omega
          have h1mod : ¬ ((2 * i.1 + 1) % 2 = 0) := by omega
          have h0div : (⟨(2 * i.1) / 2, by omega⟩ : Fin h) = i := Fin.ext (by dsimp only; omega)
          have h1div : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin h) = i := Fin.ext (by dsimp only; omega)
          simp only [Ptilde, Qtilde, h0lt, h1lt, ↓reduceDIte, h0mod, h1mod, ↓reduceIte, h0div, h1div, pairMean]
          have hv0 : vecV 0 = 1 := rfl
          have hv1 : vecV 1 = -1 := rfl
          have hw2 : vecW 2 = -1 := rfl
          have hw3 : vecW 3 = 1 := rfl
          cases (ω i).1 <;> cases (ω i).2 <;> simp only [Bool.false_eq_true, ↓reduceIte, hv0, hv1, hw2, hw3]
          · have hsub1 : u * (1 + -α * 1) / (2 * t * Lval ω) - u * (1 + -α * -1) / (2 * t * Lval ω) =
                -(α / ((h : ℝ) * Lval ω)) := by
              simp only [u]; field_simp [hh_pos.ne', ht_pos.ne', hLpos.ne']; ring
            have hsub2 : u * (1 + -α * -1) / (2 * t * Lval ω) - u * (1 + -α * 1) / (2 * t * Lval ω) =
                α / ((h : ℝ) * Lval ω) := by
              simp only [u]; field_simp [hh_pos.ne', ht_pos.ne', hLpos.ne']; ring
            rw [hsub1, hsub2, abs_neg, abs_of_pos (by positivity)]; ring
          · have hsub1 : u * (1 + α * 1) / (2 * t * Lval ω) - u * (1 + α * -1) / (2 * t * Lval ω) =
                α / ((h : ℝ) * Lval ω) := by
              simp only [u]; field_simp [hh_pos.ne', ht_pos.ne', hLpos.ne']; ring
            have hsub2 : u * (1 + α * -1) / (2 * t * Lval ω) - u * (1 + α * 1) / (2 * t * Lval ω) =
                -(α / ((h : ℝ) * Lval ω)) := by
              simp only [u]; field_simp [hh_pos.ne', ht_pos.ne', hLpos.ne']; ring
            rw [hsub1, hsub2, abs_neg, abs_of_pos (by positivity)]; ring
          · simp
          · simp
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, zero_add]
        have hc2 : (Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true)).card = h - J ω := by
          have hadd : (Finset.univ.filter (fun i : Fin h => (ω i).1 = true)).card +
              (Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true)).card = h := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
            have hun : Finset.univ.filter (fun i : Fin h => (ω i).1 = true) ∪
                Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true) = Finset.univ := by
              ext i; simp
            rw [hun, Finset.card_univ, Fintype.card_fin]
          change J ω + _ = h at hadd
          omega
        rw [hc2, Nat.cast_sub (Finset.card_filter_le _ _ |>.trans (by simp))]
        have hEq : (1 / 2 : ℝ) * (((h : ℝ) - (J ω : ℝ)) * (2 * α / ((h : ℝ) * Lval ω))) =
            α * (1 - (J ω : ℝ) / (t * Lval ω)) := by
          have h1 : (h : ℝ) * Lval ω - (h : ℝ) * (J ω : ℝ) / t = (h : ℝ) - (J ω : ℝ) := by
            simp only [Lval]; field_simp [hh_pos.ne', ht_pos.ne']; ring
          have h2 : ((h : ℝ) - (J ω : ℝ)) * t = (h : ℝ) * (Lval ω * t - (J ω : ℝ)) := by
            have := congrArg (· * t) h1
            have hmul : ((h : ℝ) * Lval ω - (h : ℝ) * (J ω : ℝ) / t) * t = (h : ℝ) * (Lval ω * t - (J ω : ℝ)) := by
              field_simp [ht_pos.ne']
            linarith only [this, hmul]
          field_simp [hh_pos.ne', hLpos.ne', ht_pos.ne']
          linarith only [h2]
        rw [hEq]
        apply mul_le_mul_of_nonneg_left _ hα0.le
        have hdiv : (J ω : ℝ) / (t * Lval ω) ≤ (J ω : ℝ) / t := by
          have hJ_nn : (0 : ℝ) ≤ (J ω : ℝ) := Nat.cast_nonneg _
          exact div_le_div_of_nonneg_left hJ_nn ht_pos (by nlinarith only [ht_pos, hL_ge1 ω])
        linarith only [hdiv]
      -- Markov's inequality on `J / t > δ / 10`: `Pr[J / t > δ / 10] ≤ 0.01`
      have hmarkov : (∑ ω ∈ Finset.univ.filter (fun ω : Fin h → Bool × Bool => δ / 10 < (J ω : ℝ) / t), priorW ω) ≤ 1 / 100 := by
        -- `E[J] = h * ρ`, so `E[J / t] = h * ρ / t = δ / 1000`
        have hexp_J : ∑ ω : Fin h → Bool × Bool, priorW ω * (J ω : ℝ) = (h : ℝ) * ρ := by
          have hJ_sum : ∀ ω, (J ω : ℝ) = ∑ i : Fin h, if (ω i).1 = true then (1 : ℝ) else 0 := by
            intro ω; simp [J, Finset.sum_boole]
          simp_rw [hJ_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hi : ∀ i : Fin h, ∑ ω : Fin h → Bool × Bool, priorW ω * (if (ω i).1 = true then (1 : ℝ) else 0) = ρ := by
            intro i
            have hfac : ∀ ω : Fin h → Bool × Bool,
                priorW ω * (if (ω i).1 = true then (1 : ℝ) else 0) =
                ∏ j : Fin h, (((if (ω j).1 then ρ else 1 - ρ) * (1 / 2 : ℝ)) *
                  if j = i then (if (ω j).1 = true then (1 : ℝ) else 0) else 1) := by
              intro ω; unfold priorW
              conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
              simp
            simp_rw [hfac]
            rw [← Fintype.prod_sum (fun j (cfg : Bool × Bool) =>
              ((if cfg.1 then ρ else 1 - ρ) * (1 / 2 : ℝ)) *
                if j = i then (if cfg.1 = true then (1 : ℝ) else 0) else 1)]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            have hrest : ∏ j ∈ Finset.univ.erase i,
                ∑ cfg : Bool × Bool, ((if cfg.1 then ρ else 1 - ρ) * (1 / 2 : ℝ)) *
                  (if j = i then (if cfg.1 = true then (1 : ℝ) else 0) else 1) = 1 := by
              refine Finset.prod_eq_one fun j hj => ?_
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              rw [Fintype.sum_prod_type]; simp [hne]; ring
            rw [hrest, mul_one, Fintype.sum_prod_type]; simp; ring
          simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1 : (δ / 10) * ∑ ω ∈ Finset.univ.filter (fun ω : Fin h → Bool × Bool => δ / 10 < (J ω : ℝ) / t), priorW ω ≤
            ∑ ω : Fin h → Bool × Bool, priorW ω * ((J ω : ℝ) / t) := by
          rw [Finset.mul_sum]
          calc
            _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin h → Bool × Bool => δ / 10 < (J ω : ℝ) / t),
                  priorW ω * ((J ω : ℝ) / t) := by
              refine Finset.sum_le_sum fun ω hω => ?_
              have hgt := (Finset.mem_filter.mp hω).2
              have := mul_le_mul_of_nonneg_left hgt.le (hprior_nn ω)
              linarith
            _ ≤ ∑ ω : Fin h → Bool × Bool, priorW ω * ((J ω : ℝ) / t) :=
              Finset.sum_le_univ_sum_of_nonneg fun ω =>
                mul_nonneg (hprior_nn ω) (div_nonneg (Nat.cast_nonneg _) ht_pos.le)
        have h2 : ∑ ω : Fin h → Bool × Bool, priorW ω * ((J ω : ℝ) / t) = δ / 1000 := by
          simp_rw [← mul_div_assoc, ← Finset.sum_div, hexp_J]
          simp only [ρ, u]; field_simp [hh_pos.ne', ht_pos.ne']
        rw [h2] at h1
        have h3 : (δ / 10) * (1 / 100 : ℝ) = δ / 1000 := by ring
        nlinarith only [h1, h3, hδ0]
      -- Core Poissonization-shuffling identity for a fixed realization `(b, ω)`:
      -- `∑' y, (∏ i, pois4 (pairMean b (ω i)) (y i)) * ψ y`
      -- `= Pr[N_P ≥ n ∧ N_Q ≥ n] * π.acceptProb (Ptilde ω) (Qtilde b ω) + Pr[N_P < n ∨ N_Q < n]`
      have hreal_eval : ∀ (b : Bool) (ω : Fin h → Bool × Bool),
          let pPois : (Fin h → Fin 4 → ℕ) → ℝ := fun y => ∏ i : Fin h, pois4 (pairMean b (ω i)) (y i)
          let pShort : ℝ := ∑' y : Fin h → Fin 4 → ℕ, if n ≤ NP y ∧ n ≤ NQ y then 0 else pPois y
          HasSum pPois 1 ∧
          pShort ≤ 2 / 100 ∧
          (∑' y, pPois y * ψ y) = (1 - pShort) * π.acceptProb (Ptilde ω) (Qtilde b ω) + pShort := by
        intro b ω
        dsimp only
        set pPois : (Fin h → Fin 4 → ℕ) → ℝ := fun y => ∏ i : Fin h, pois4 (pairMean b (ω i)) (y i)
        have hpPois_nn : ∀ y, 0 ≤ pPois y := fun y =>
          Finset.prod_nonneg fun i _ => pois4_nonneg (hpairMean_nn b (ω i)) (y i)
        have hpPois_has : HasSum pPois 1 := by
          -- Product of `h` 4D Poisson PMFs sums to `1`
          have h1 : ∀ i : Fin h, HasSum (pois4 (pairMean b (ω i))) 1 :=
            fun i => hasSum_pois4 (hpairMean_nn b (ω i))
          -- Induction on `h` for arbitrary family of HasSum 1
          clear h1
          have hprod_has : ∀ {m : ℕ} (f : Fin m → (Fin 4 → ℕ) → ℝ),
              (∀ i y, 0 ≤ f i y) → (∀ i, HasSum (f i) 1) →
              HasSum (fun y : Fin m → Fin 4 → ℕ => ∏ i : Fin m, f i (y i)) 1 := by
            intro m
            induction m with
            | zero =>
              intro f _ _; simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact hasSum_unique _
            | succ m ih =>
              intro f hf0 hf1
              let e : (Fin (m + 1) → Fin 4 → ℕ) ≃ (Fin m → Fin 4 → ℕ) × (Fin 4 → ℕ) :=
                { toFun := fun y => (fun i => y i.castSucc, y (Fin.last m))
                  invFun := fun z i => if hi : i.1 < m then z.1 ⟨i.1, hi⟩ else z.2
                  left_inv := fun y => by
                    funext i; dsimp only; split_ifs with hi
                    · rfl
                    · have : i = Fin.last m := Fin.ext (by have := i.2; simp [Fin.last]; omega)
                      rw [this]
                  right_inv := fun z => by
                    rcases z with ⟨a, c⟩
                    refine Prod.ext (funext fun i => ?_) ?_
                    · simp [i.2]
                    · simp [Fin.last] }
              rw [← e.symm.hasSum_iff]
              have hprev := ih (fun i => f i.castSucc) (fun i => hf0 i.castSucc) (fun i => hf1 i.castSucc)
              have hmul := hasSum_prod_mul hprev (hf1 (Fin.last m))
                (fun y => Finset.prod_nonneg fun i _ => hf0 i.castSucc (y i))
                (hf0 (Fin.last m))
              rw [mul_one] at hmul
              refine hmul.congr_fun fun z => ?_
              simp only [Function.comp_apply, Fin.prod_univ_castSucc, e, Equiv.coe_fn_symm_mk]
              congr 1
              · refine Finset.prod_congr rfl fun i _ => by simp [i.2]
              · simp [Fin.last]
          exact hprod_has (fun i => pois4 (pairMean b (ω i)))
            (fun i y => pois4_nonneg (hpairMean_nn b (ω i)) y)
            (fun i => hasSum_pois4 (hpairMean_nn b (ω i)))
        -- For every `(mP, mQ) : ℕ × ℕ`, sum `pPois y` and `pPois y * ψ y` over the finite fiber `NP y = mP ∧ NQ y = mQ`!
        have hLpos : 0 < Lval ω := lt_of_lt_of_le (by norm_num) (hL_ge1 ω)
        -- First factor `pPois y` into `P`-part and `Q`-part:
        have hpPois_eq_multinom : ∀ (y : Fin h → Fin 4 → ℕ),
            pPois y =
              (poisPMF (2 * t * Lval ω) (NP y) *
                (((NP y).factorial : ℝ) / ∏ i : Fin h, ((y i 0).factorial : ℝ) * ((y i 1).factorial : ℝ)) *
                ∏ i : Fin h, Ptilde ω ⟨2 * i.1, by omega⟩ ^ (y i 0) * Ptilde ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 1)) *
              (poisPMF (2 * t * Lval ω) (NQ y) *
                (((NQ y).factorial : ℝ) / ∏ i : Fin h, ((y i 2).factorial : ℝ) * ((y i 3).factorial : ℝ)) *
                ∏ i : Fin h, Qtilde b ω ⟨2 * i.1, by omega⟩ ^ (y i 2) * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 3)) := by
          intro y
          have hP_sum_lam : ∑ i : Fin h, (pairMean b (ω i) 0 + pairMean b (ω i) 1) = 2 * t * Lval ω := by
            have hterm : ∀ i : Fin h, pairMean b (ω i) 0 + pairMean b (ω i) 1 =
                if (ω i).1 = true then 2 else 2 * u := by
              intro i; unfold pairMean; cases b <;> cases (ω i).1 <;> cases (ω i).2 <;> simp [vecV, vecW] <;> ring
            simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
            have hc1 : (Finset.univ.filter (fun i : Fin h => (ω i).1 = true)).card = J ω := rfl
            have hc2 : (Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true)).card = h - J ω := by
              have hadd : (Finset.univ.filter (fun i : Fin h => (ω i).1 = true)).card +
                  (Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true)).card = h := by
                rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
                have hun : Finset.univ.filter (fun i : Fin h => (ω i).1 = true) ∪
                    Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true) = Finset.univ := by
                  ext i; simp [em]
                rw [hun, Finset.card_univ, Fintype.card_fin]
              omega
            rw [hc1, hc2, Nat.cast_sub (Finset.card_filter_le _ _ |>.trans (by simp))]
            simp only [Lval, u]; field_simp [hh_pos.ne', ht_pos.ne']; ring
          have hQ_sum_lam : ∑ i : Fin h, (pairMean b (ω i) 2 + pairMean b (ω i) 3) = 2 * t * Lval ω := by
            have hterm : ∀ i : Fin h, pairMean b (ω i) 2 + pairMean b (ω i) 3 =
                if (ω i).1 = true then 2 else 2 * u := by
              intro i; unfold pairMean; cases b <;> cases (ω i).1 <;> cases (ω i).2 <;> simp [vecV, vecW] <;> ring
            simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
            have hc1 : (Finset.univ.filter (fun i : Fin h => (ω i).1 = true)).card = J ω := rfl
            have hc2 : (Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true)).card = h - J ω := by
              have hadd : (Finset.univ.filter (fun i : Fin h => (ω i).1 = true)).card +
                  (Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true)).card = h := by
                rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
                have hun : Finset.univ.filter (fun i : Fin h => (ω i).1 = true) ∪
                    Finset.univ.filter (fun i : Fin h => ¬ (ω i).1 = true) = Finset.univ := by
                  ext i; simp [em]
                rw [hun, Finset.card_univ, Fintype.card_fin]
              omega
            rw [hc1, hc2, Nat.cast_sub (Finset.card_filter_le _ _ |>.trans (by simp))]
            simp only [Lval, u]; field_simp [hh_pos.ne', ht_pos.ne']; ring
          have hP_mean : ∀ i : Fin h,
              pairMean b (ω i) 0 = 2 * t * Lval ω * Ptilde ω ⟨2 * i.1, by omega⟩ ∧
              pairMean b (ω i) 1 = 2 * t * Lval ω * Ptilde ω ⟨2 * i.1 + 1, by omega⟩ := by
            intro i
            have hi := i.2
            have h0lt : 2 * i.1 < 2 * h := by omega
            have h1lt : 2 * i.1 + 1 < 2 * h := by omega
            have h0mod : (2 * i.1) % 2 = 0 := by omega
            have h1mod : ¬ ((2 * i.1 + 1) % 2 = 0) := by omega
            have h0div : (⟨(2 * i.1) / 2, by omega⟩ : Fin h) = i := Fin.ext (show (2 * i.1) / 2 = i.1 by omega)
            have h1div : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin h) = i := Fin.ext (show (2 * i.1 + 1) / 2 = i.1 by omega)
            have hpm0 : pairMean b (ω i) 0 = pairMean false (ω i) 0 := by
              unfold pairMean; cases b <;> cases (ω i).1 <;> cases (ω i).2 <;> simp [vecV, vecW]
            have hpm1 : pairMean b (ω i) 1 = pairMean false (ω i) 1 := by
              unfold pairMean; cases b <;> cases (ω i).1 <;> cases (ω i).2 <;> simp [vecV, vecW]
            constructor <;> (simp only [Ptilde, h0lt, h1lt, ↓reduceDIte, h0mod, h1mod, ↓reduceIte, h0div, h1div, hpm0, hpm1]; field_simp [ht_pos.ne', hLpos.ne'])
          have hQ_mean : ∀ i : Fin h,
              pairMean b (ω i) 2 = 2 * t * Lval ω * Qtilde b ω ⟨2 * i.1, by omega⟩ ∧
              pairMean b (ω i) 3 = 2 * t * Lval ω * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩ := by
            intro i
            have hi := i.2
            have h0lt : 2 * i.1 < 2 * h := by omega
            have h1lt : 2 * i.1 + 1 < 2 * h := by omega
            have h0mod : (2 * i.1) % 2 = 0 := by omega
            have h1mod : ¬ ((2 * i.1 + 1) % 2 = 0) := by omega
            have h0div : (⟨(2 * i.1) / 2, by omega⟩ : Fin h) = i := Fin.ext (show (2 * i.1) / 2 = i.1 by omega)
            have h1div : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin h) = i := Fin.ext (show (2 * i.1 + 1) / 2 = i.1 by omega)
            constructor <;> (simp only [Qtilde, h0lt, h1lt, ↓reduceDIte, h0mod, h1mod, ↓reduceIte, h0div, h1div]; field_simp [ht_pos.ne', hLpos.ne'])
          have hP_fac :
              (∏ i : Fin h, poisPMF (pairMean b (ω i) 0) (y i 0) * poisPMF (pairMean b (ω i) 1) (y i 1)) =
              poisPMF (2 * t * Lval ω) (NP y) *
                (((NP y).factorial : ℝ) / ∏ i : Fin h, ((y i 0).factorial : ℝ) * ((y i 1).factorial : ℝ)) *
                ∏ i : Fin h, Ptilde ω ⟨2 * i.1, by omega⟩ ^ (y i 0) * Ptilde ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 1) := by
            unfold poisPMF
            simp_rw [(hP_mean _).1, (hP_mean _).2]
            have hexp : ∏ i : Fin h, (Real.exp (-(2 * t * Lval ω * Ptilde ω ⟨2 * i.1, by omega⟩)) *
                Real.exp (-(2 * t * Lval ω * Ptilde ω ⟨2 * i.1 + 1, by omega⟩))) =
                Real.exp (-(2 * t * Lval ω)) := by
              simp_rw [← Real.exp_add, ← Real.exp_sum]
              congr 1
              have : ∑ i : Fin h, (-(2 * t * Lval ω * Ptilde ω ⟨2 * i.1, by omega⟩) +
                  -(2 * t * Lval ω * Ptilde ω ⟨2 * i.1 + 1, by omega⟩)) =
                  -(∑ i : Fin h, (pairMean b (ω i) 0 + pairMean b (ω i) 1)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [(hP_mean i).1, (hP_mean i).2]; ring
              rw [this, hP_sum_lam]
            have hpow : ∏ i : Fin h, ((2 * t * Lval ω) ^ (y i 0) * (2 * t * Lval ω) ^ (y i 1)) =
                (2 * t * Lval ω) ^ (NP y) := by
              simp_rw [← pow_add]; rw [Finset.prod_pow_eq_pow_sum]
            have hprod_rew :
                (∏ i : Fin h,
                  (Real.exp (-(2 * t * Lval ω * Ptilde ω ⟨2 * i.1, by omega⟩)) *
                    (2 * t * Lval ω * Ptilde ω ⟨2 * i.1, by omega⟩) ^ (y i 0) / ((y i 0).factorial : ℝ)) *
                  (Real.exp (-(2 * t * Lval ω * Ptilde ω ⟨2 * i.1 + 1, by omega⟩)) *
                    (2 * t * Lval ω * Ptilde ω ⟨2 * i.1 + 1, by omega⟩) ^ (y i 1) / ((y i 1).factorial : ℝ))) =
                (∏ i : Fin h, (Real.exp (-(2 * t * Lval ω * Ptilde ω ⟨2 * i.1, by omega⟩)) *
                  Real.exp (-(2 * t * Lval ω * Ptilde ω ⟨2 * i.1 + 1, by omega⟩)))) *
                (∏ i : Fin h, ((2 * t * Lval ω) ^ (y i 0) * (2 * t * Lval ω) ^ (y i 1))) *
                (∏ i : Fin h, Ptilde ω ⟨2 * i.1, by omega⟩ ^ (y i 0) * Ptilde ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 1)) /
                (∏ i : Fin h, ((y i 0).factorial : ℝ) * ((y i 1).factorial : ℝ)) := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [mul_pow, mul_pow]; ring
            rw [hprod_rew, hexp, hpow]
            have hNPfac : ((NP y).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hNPfac]
          have hQ_fac :
              (∏ i : Fin h, poisPMF (pairMean b (ω i) 2) (y i 2) * poisPMF (pairMean b (ω i) 3) (y i 3)) =
              poisPMF (2 * t * Lval ω) (NQ y) *
                (((NQ y).factorial : ℝ) / ∏ i : Fin h, ((y i 2).factorial : ℝ) * ((y i 3).factorial : ℝ)) *
                ∏ i : Fin h, Qtilde b ω ⟨2 * i.1, by omega⟩ ^ (y i 2) * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 3) := by
            unfold poisPMF
            simp_rw [(hQ_mean _).1, (hQ_mean _).2]
            have hexp : ∏ i : Fin h, (Real.exp (-(2 * t * Lval ω * Qtilde b ω ⟨2 * i.1, by omega⟩)) *
                Real.exp (-(2 * t * Lval ω * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩))) =
                Real.exp (-(2 * t * Lval ω)) := by
              simp_rw [← Real.exp_add, ← Real.exp_sum]
              congr 1
              have : ∑ i : Fin h, (-(2 * t * Lval ω * Qtilde b ω ⟨2 * i.1, by omega⟩) +
                  -(2 * t * Lval ω * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩)) =
                  -(∑ i : Fin h, (pairMean b (ω i) 2 + pairMean b (ω i) 3)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [(hQ_mean i).1, (hQ_mean i).2]; ring
              rw [this, hQ_sum_lam]
            have hpow : ∏ i : Fin h, ((2 * t * Lval ω) ^ (y i 2) * (2 * t * Lval ω) ^ (y i 3)) =
                (2 * t * Lval ω) ^ (NQ y) := by
              simp_rw [← pow_add]; rw [Finset.prod_pow_eq_pow_sum]
            have hprod_rew :
                (∏ i : Fin h,
                  (Real.exp (-(2 * t * Lval ω * Qtilde b ω ⟨2 * i.1, by omega⟩)) *
                    (2 * t * Lval ω * Qtilde b ω ⟨2 * i.1, by omega⟩) ^ (y i 2) / ((y i 2).factorial : ℝ)) *
                  (Real.exp (-(2 * t * Lval ω * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩)) *
                    (2 * t * Lval ω * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩) ^ (y i 3) / ((y i 3).factorial : ℝ))) =
                (∏ i : Fin h, (Real.exp (-(2 * t * Lval ω * Qtilde b ω ⟨2 * i.1, by omega⟩)) *
                  Real.exp (-(2 * t * Lval ω * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩)))) *
                (∏ i : Fin h, ((2 * t * Lval ω) ^ (y i 2) * (2 * t * Lval ω) ^ (y i 3))) *
                (∏ i : Fin h, Qtilde b ω ⟨2 * i.1, by omega⟩ ^ (y i 2) * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 3)) /
                (∏ i : Fin h, ((y i 2).factorial : ℝ) * ((y i 3).factorial : ℝ)) := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [mul_pow, mul_pow]; ring
            rw [hprod_rew, hexp, hpow]
            have hNQfac : ((NQ y).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hNQfac]
          rw [← hP_fac, ← hQ_fac, ← Finset.prod_mul_distrib]
          simp only [pPois, pois4, Fin.prod_univ_four]
          refine Finset.prod_congr rfl fun i _ => by ring
        -- Now evaluate fiberwise over `(mP, mQ) : ℕ × ℕ`!
        have hfiber_sum : ∀ (mP mQ : ℕ),
            (∑' y : Fin h → Fin 4 → ℕ, if NP y = mP ∧ NQ y = mQ then pPois y else 0) =
              poisPMF (2 * t * Lval ω) mP * poisPMF (2 * t * Lval ω) mQ ∧
            (n ≤ mP → n ≤ mQ →
              (∑' y : Fin h → Fin 4 → ℕ, if NP y = mP ∧ NQ y = mQ then pPois y * ψ y else 0) =
              poisPMF (2 * t * Lval ω) mP * poisPMF (2 * t * Lval ω) mQ * π.acceptProb (Ptilde ω) (Qtilde b ω)) := by
          intro mP mQ
          -- The set of `y` with `NP y = mP ∧ NQ y = mQ` is finite (each `y i r ≤ mP + mQ`)!
          let box : Finset (Fin h → Fin 4 → ℕ) :=
            Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.range (mP + mQ + 1)
          have hmem_box : ∀ y, NP y = mP ∧ NQ y = mQ → y ∈ box := by
            intro y ⟨h1, h2⟩
            simp only [box, Fintype.mem_piFinset, Finset.mem_range]
            intro i r
            have hiP : y i 0 + y i 1 ≤ mP := by
              rw [← h1]; exact Finset.single_le_sum (f := fun j => y j 0 + y j 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have hiQ : y i 2 + y i 3 ≤ mQ := by
              rw [← h2]; exact Finset.single_le_sum (f := fun j => y j 2 + y j 3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            fin_cases r
            · exact Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) (le_trans hiP (Nat.le_add_right _ _)))
            · exact Nat.lt_succ_of_le (le_trans (Nat.le_add_left _ _) (le_trans hiP (Nat.le_add_right _ _)))
            · exact Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) (le_trans hiQ (Nat.le_add_left _ _)))
            · exact Nat.lt_succ_of_le (le_trans (Nat.le_add_left _ _) (le_trans hiQ (Nat.le_add_left _ _)))
          have htsum_eq_fin : ∀ (g : (Fin h → Fin 4 → ℕ) → ℝ),
              (∑' y, if NP y = mP ∧ NQ y = mQ then g y else 0) =
              ∑ y ∈ box.filter (fun y => NP y = mP ∧ NQ y = mQ), g y := by
            intro g
            rw [tsum_eq_sum (s := box.filter (fun y => NP y = mP ∧ NQ y = mQ))]
            · refine Finset.sum_congr rfl fun y hy => by rw [if_pos (Finset.mem_filter.mp hy).2]
            · intro y hy
              have hnot : ¬ (NP y = mP ∧ NQ y = mQ) := fun h => hy (Finset.mem_filter.mpr ⟨hmem_box y h, h⟩)
              rw [if_neg hnot]
          -- Helper: for any `x : Fin mP → Fin k` with `∀ r, (x r).1 < 2h` and `histOf x = histP y`,
          -- `prodProb (Ptilde ω) x = ∏ i, Ptilde ω (2i)^{y i 0} * Ptilde ω (2i+1)^{y i 1}`.
          have hprod_histP : ∀ (y : Fin h → Fin 4 → ℕ) (x : Fin (NP y) → Fin k),
              (∀ r, (x r).1 < 2 * h) → histOf x = histP y →
              prodProb (Ptilde ω) x =
                ∏ i : Fin h, Ptilde ω ⟨2 * i.1, by omega⟩ ^ (y i 0) * Ptilde ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 1) := by
            intro y x hx hhist
            unfold prodProb
            rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (NP y))))
              (t := (Finset.univ : Finset (Fin h)))
              (g := fun r => (⟨(x r).1 / 2, by have := hx r; omega⟩ : Fin h))
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hsplit : Finset.univ.filter (fun r : Fin (NP y) => (⟨(x r).1 / 2, by have := hx r; omega⟩ : Fin h) = i) =
                Finset.univ.filter (fun r => (x r).1 = 2 * i.1) ∪ Finset.univ.filter (fun r => (x r).1 = 2 * i.1 + 1) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff]
              omega
            rw [hsplit, Finset.prod_union (Finset.disjoint_filter.mpr fun r _ h1 h2 => by omega)]
            have h0 : ∏ r ∈ Finset.univ.filter (fun r : Fin (NP y) => (x r).1 = 2 * i.1), Ptilde ω (x r) =
                Ptilde ω ⟨2 * i.1, by omega⟩ ^ (y i 0) := by
              have hcongr : ∏ r ∈ Finset.univ.filter (fun r : Fin (NP y) => (x r).1 = 2 * i.1), Ptilde ω (x r) =
                  ∏ _r ∈ Finset.univ.filter (fun r : Fin (NP y) => (x r).1 = 2 * i.1), Ptilde ω ⟨2 * i.1, by omega⟩ :=
                Finset.prod_congr rfl fun r hr => congrArg (Ptilde ω) (Fin.ext (Finset.mem_filter.mp hr).2)
              rw [hcongr, Finset.prod_const]
              have hc : (Finset.univ.filter (fun r : Fin (NP y) => (x r).1 = 2 * i.1)).card = y i 0 := by
                have := congrFun (congrFun hhist i) 0; simpa [histOf, histP] using this
              rw [hc]
            have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin (NP y) => (x r).1 = 2 * i.1 + 1), Ptilde ω (x r) =
                Ptilde ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 1) := by
              have hcongr : ∏ r ∈ Finset.univ.filter (fun r : Fin (NP y) => (x r).1 = 2 * i.1 + 1), Ptilde ω (x r) =
                  ∏ _r ∈ Finset.univ.filter (fun r : Fin (NP y) => (x r).1 = 2 * i.1 + 1), Ptilde ω ⟨2 * i.1 + 1, by omega⟩ :=
                Finset.prod_congr rfl fun r hr => congrArg (Ptilde ω) (Fin.ext (Finset.mem_filter.mp hr).2)
              rw [hcongr, Finset.prod_const]
              have hc : (Finset.univ.filter (fun r : Fin (NP y) => (x r).1 = 2 * i.1 + 1)).card = y i 1 := by
                have := congrFun (congrFun hhist i) 1; simpa [histOf, histP] using this
              rw [hc]
            rw [h0, h1]
          have hprod_histQ : ∀ (y : Fin h → Fin 4 → ℕ) (x : Fin (NQ y) → Fin k),
              (∀ r, (x r).1 < 2 * h) → histOf x = histQ y →
              prodProb (Qtilde b ω) x =
                ∏ i : Fin h, Qtilde b ω ⟨2 * i.1, by omega⟩ ^ (y i 2) * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 3) := by
            intro y x hx hhist
            unfold prodProb
            rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (NQ y))))
              (t := (Finset.univ : Finset (Fin h)))
              (g := fun r => (⟨(x r).1 / 2, by have := hx r; omega⟩ : Fin h))
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hsplit : Finset.univ.filter (fun r : Fin (NQ y) => (⟨(x r).1 / 2, by have := hx r; omega⟩ : Fin h) = i) =
                Finset.univ.filter (fun r => (x r).1 = 2 * i.1) ∪ Finset.univ.filter (fun r => (x r).1 = 2 * i.1 + 1) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff]
              omega
            rw [hsplit, Finset.prod_union (Finset.disjoint_filter.mpr fun r _ h1 h2 => by omega)]
            have h0 : ∏ r ∈ Finset.univ.filter (fun r : Fin (NQ y) => (x r).1 = 2 * i.1), Qtilde b ω (x r) =
                Qtilde b ω ⟨2 * i.1, by omega⟩ ^ (y i 2) := by
              have hcongr : ∏ r ∈ Finset.univ.filter (fun r : Fin (NQ y) => (x r).1 = 2 * i.1), Qtilde b ω (x r) =
                  ∏ _r ∈ Finset.univ.filter (fun r : Fin (NQ y) => (x r).1 = 2 * i.1), Qtilde b ω ⟨2 * i.1, by omega⟩ :=
                Finset.prod_congr rfl fun r hr => congrArg (Qtilde b ω) (Fin.ext (Finset.mem_filter.mp hr).2)
              rw [hcongr, Finset.prod_const]
              have hc : (Finset.univ.filter (fun r : Fin (NQ y) => (x r).1 = 2 * i.1)).card = y i 2 := by
                have := congrFun (congrFun hhist i) 0; simpa [histOf, histQ] using this
              rw [hc]
            have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin (NQ y) => (x r).1 = 2 * i.1 + 1), Qtilde b ω (x r) =
                Qtilde b ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 3) := by
              have hcongr : ∏ r ∈ Finset.univ.filter (fun r : Fin (NQ y) => (x r).1 = 2 * i.1 + 1), Qtilde b ω (x r) =
                  ∏ _r ∈ Finset.univ.filter (fun r : Fin (NQ y) => (x r).1 = 2 * i.1 + 1), Qtilde b ω ⟨2 * i.1 + 1, by omega⟩ :=
                Finset.prod_congr rfl fun r hr => congrArg (Qtilde b ω) (Fin.ext (Finset.mem_filter.mp hr).2)
              rw [hcongr, Finset.prod_const]
              have hc : (Finset.univ.filter (fun r : Fin (NQ y) => (x r).1 = 2 * i.1 + 1)).card = y i 3 := by
                have := congrFun (congrFun hhist i) 1; simpa [histOf, histQ] using this
              rw [hc]
            rw [h0, h1]
          -- Rewrite any sum over `box.filter (NP = mP ∧ NQ = mQ)` as a sum over `(x, x')`!
          have hfiber_gen : ∀ (F : (Fin mP → Fin k) → (Fin mQ → Fin k) → ℝ),
              (∑ y ∈ box.filter (fun y => NP y = mP ∧ NQ y = mQ),
                pPois y *
                  ((∑ x ∈ Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y),
                    ∑ x' ∈ Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y),
                      F x x') /
                   (((Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y)).card : ℝ) *
                    ((Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y)).card : ℝ)))) =
              poisPMF (2 * t * Lval ω) mP * poisPMF (2 * t * Lval ω) mQ *
                ∑ x : Fin mP → Fin k, ∑ x' : Fin mQ → Fin k, prodProb (Ptilde ω) x * prodProb (Qtilde b ω) x' * F x x' := by
            intro F
            have hterm : ∀ y ∈ box.filter (fun y => NP y = mP ∧ NQ y = mQ),
                pPois y *
                  ((∑ x ∈ Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y),
                    ∑ x' ∈ Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y),
                      F x x') /
                   (((Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y)).card : ℝ) *
                    ((Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y)).card : ℝ))) =
                poisPMF (2 * t * Lval ω) mP * poisPMF (2 * t * Lval ω) mQ *
                  ∑ x ∈ Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y),
                  ∑ x' ∈ Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y),
                    prodProb (Ptilde ω) x * prodProb (Qtilde b ω) x' * F x x' := by
              intro y hy
              rcases (Finset.mem_filter.mp hy).2 with ⟨hNP, hNQ⟩
              have hcP := card_histOf_eq (k := k) (h := h) (m := mP) (by omega) (histP y) (by simpa [NP, histP] using hNP)
              have hcQ := card_histOf_eq (k := k) (h := h) (m := mQ) (by omega) (histQ y) (by simpa [NQ, histQ] using hNQ)
              have hfacP_ne : (∏ i : Fin h, ((y i 0).factorial : ℝ) * ((y i 1).factorial : ℝ)) ≠ 0 :=
                (Finset.prod_pos fun i _ => by positivity).ne'
              have hfacQ_ne : (∏ i : Fin h, ((y i 2).factorial : ℝ) * ((y i 3).factorial : ℝ)) ≠ 0 :=
                (Finset.prod_pos fun i _ => by positivity).ne'
              have hcP_eq : ((Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y)).card : ℝ) =
                  (mP.factorial : ℝ) / ∏ i : Fin h, ((y i 0).factorial : ℝ) * ((y i 1).factorial : ℝ) := by
                rw [eq_div_iff hfacP_ne]; simpa [histP] using hcP
              have hcQ_eq : ((Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y)).card : ℝ) =
                  (mQ.factorial : ℝ) / ∏ i : Fin h, ((y i 2).factorial : ℝ) * ((y i 3).factorial : ℝ) := by
                rw [eq_div_iff hfacQ_ne]; simpa [histQ] using hcQ
              have hcP_ne : ((Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y)).card : ℝ) ≠ 0 := by
                rw [hcP_eq]; exact div_ne_zero (by positivity) hfacP_ne
              have hcQ_ne : ((Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y)).card : ℝ) ≠ 0 := by
                rw [hcQ_eq]; exact div_ne_zero (by positivity) hfacQ_ne
              rw [hpPois_eq_multinom y, hNP, hNQ, ← hcP_eq, ← hcQ_eq]
              have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y),
                  ∀ x' ∈ Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y),
                  prodProb (Ptilde ω) x * prodProb (Qtilde b ω) x' =
                  (∏ i : Fin h, Ptilde ω ⟨2 * i.1, by omega⟩ ^ (y i 0) * Ptilde ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 1)) *
                  (∏ i : Fin h, Qtilde b ω ⟨2 * i.1, by omega⟩ ^ (y i 2) * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 3)) := by
                intro x hx x' hx'
                rcases (Finset.mem_filter.mp hx).2 with ⟨hx1, hx2⟩
                rcases (Finset.mem_filter.mp hx').2 with ⟨hx'1, hx'2⟩
                have hp1 : prodProb (Ptilde ω) x =
                    ∏ i : Fin h, Ptilde ω ⟨2 * i.1, by omega⟩ ^ (y i 0) * Ptilde ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 1) := by
                  subst hNP; exact hprod_histP y x hx1 hx2
                have hp2 : prodProb (Qtilde b ω) x' =
                    ∏ i : Fin h, Qtilde b ω ⟨2 * i.1, by omega⟩ ^ (y i 2) * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 3) := by
                  subst hNQ; exact hprod_histQ y x' hx'1 hx'2
                rw [hp1, hp2]
              have hrhs_pull :
                  ∑ x ∈ Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y),
                  ∑ x' ∈ Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y),
                    prodProb (Ptilde ω) x * prodProb (Qtilde b ω) x' * F x x' =
                  ((∏ i : Fin h, Ptilde ω ⟨2 * i.1, by omega⟩ ^ (y i 0) * Ptilde ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 1)) *
                   (∏ i : Fin h, Qtilde b ω ⟨2 * i.1, by omega⟩ ^ (y i 2) * Qtilde b ω ⟨2 * i.1 + 1, by omega⟩ ^ (y i 3))) *
                  ∑ x ∈ Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y),
                  ∑ x' ∈ Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y),
                    F x x' := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x' hx' => ?_
                rw [hconst x hx x' hx']
              rw [hrhs_pull]
              field_simp [hcP_ne, hcQ_ne]
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
            congr 1
            -- Sum over `y ∈ box.filter (NP = mP ∧ NQ = mQ)` partitions all `(x, x')` supported on `< 2h`!
            have hzero_out :
                ∑ x : Fin mP → Fin k, ∑ x' : Fin mQ → Fin k, prodProb (Ptilde ω) x * prodProb (Qtilde b ω) x' * F x x' =
                ∑ x ∈ Finset.univ.filter (fun x : Fin mP → Fin k => ∀ r, (x r).1 < 2 * h),
                ∑ x' ∈ Finset.univ.filter (fun x' : Fin mQ → Fin k => ∀ r, (x' r).1 < 2 * h),
                  prodProb (Ptilde ω) x * prodProb (Qtilde b ω) x' * F x x' := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : ∀ r, (x r).1 < 2 * h
              · rw [if_pos hx, Finset.sum_filter]
                refine Finset.sum_congr rfl fun x' _ => ?_
                by_cases hx' : ∀ r, (x' r).1 < 2 * h
                · rw [if_pos hx']
                · rw [if_neg hx']; push Not at hx'; rcases hx' with ⟨r0, hr0⟩
                  have h0 : prodProb (Qtilde b ω) x' = 0 := by
                    unfold prodProb; apply Finset.prod_eq_zero (Finset.mem_univ r0)
                    simp [Qtilde, not_lt.mpr hr0]
                  simp [h0]
              · rw [if_neg hx]; push Not at hx; rcases hx with ⟨r0, hr0⟩
                have h0 : prodProb (Ptilde ω) x = 0 := by
                  unfold prodProb; apply Finset.prod_eq_zero (Finset.mem_univ r0)
                  simp [Ptilde, not_lt.mpr hr0]
                simp [h0]
            rw [hzero_out]
            -- Fiberwise over `(x, x') ↦ combined histogram y`
            let combHist : (Fin mP → Fin k) → (Fin mQ → Fin k) → Fin h → Fin 4 → ℕ :=
              fun x x' i => ![histOf x i 0, histOf x i 1, histOf x' i 0, histOf x' i 1]
            rw [← Finset.sum_product']
            rw [← Finset.sum_fiberwise_of_maps_to (t := box.filter (fun y => NP y = mP ∧ NQ y = mQ))
              (g := fun p : (Fin mP → Fin k) × (Fin mQ → Fin k) => combHist p.1 p.2) (fun p hp => by
                rcases Finset.mem_product.mp hp with ⟨hx, hx'⟩
                have hNP' : NP (combHist p.1 p.2) = mP := sum_histOf p.1 (Finset.mem_filter.mp hx).2
                have hNQ' : NQ (combHist p.1 p.2) = mQ := sum_histOf p.2 (Finset.mem_filter.mp hx').2
                exact Finset.mem_filter.mpr ⟨hmem_box _ ⟨hNP', hNQ'⟩, ⟨hNP', hNQ'⟩⟩)]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_product']
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext ⟨x, x'⟩
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hx, hhist1⟩, ⟨hx', hhist2⟩⟩
              refine ⟨⟨hx, hx'⟩, ?_⟩
              funext i r; fin_cases r
              · simpa [combHist, histP] using congrFun (congrFun hhist1 i) 0
              · simpa [combHist, histP] using congrFun (congrFun hhist1 i) 1
              · simpa [combHist, histQ] using congrFun (congrFun hhist2 i) 0
              · simpa [combHist, histQ] using congrFun (congrFun hhist2 i) 1
            · rintro ⟨⟨hx, hx'⟩, hcomb⟩
              refine ⟨⟨hx, ?_⟩, ⟨hx', ?_⟩⟩
              · funext i j; fin_cases j
                · simpa [combHist, histP] using congrFun (congrFun hcomb i) 0
                · simpa [combHist, histP] using congrFun (congrFun hcomb i) 1
              · funext i j; fin_cases j
                · simpa [combHist, histQ] using congrFun (congrFun hcomb i) 2
                · simpa [combHist, histQ] using congrFun (congrFun hcomb i) 3
          constructor
          · rw [htsum_eq_fin]
            have h1 := hfiber_gen (fun _ _ => 1)
            have hlhs_eq :
                (∑ y ∈ box.filter (fun y => NP y = mP ∧ NQ y = mQ), pPois y) =
                ∑ y ∈ box.filter (fun y => NP y = mP ∧ NQ y = mQ),
                  pPois y *
                    ((∑ _x ∈ Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y),
                      ∑ _x' ∈ Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y),
                        (1 : ℝ)) /
                     (((Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y)).card : ℝ) *
                      ((Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y)).card : ℝ))) := by
              refine Finset.sum_congr rfl fun y hy => ?_
              rcases (Finset.mem_filter.mp hy).2 with ⟨hNP, hNQ⟩
              have hcP := card_histOf_eq (k := k) (h := h) (m := mP) (by omega) (histP y) (by simpa [NP, histP] using hNP)
              have hcQ := card_histOf_eq (k := k) (h := h) (m := mQ) (by omega) (histQ y) (by simpa [NQ, histQ] using hNQ)
              have hcP_ne : ((Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y)).card : ℝ) ≠ 0 := by
                intro h0; rw [h0, zero_mul] at hcP; exact (by positivity : (0 : ℝ) < (mP.factorial : ℝ)).ne' hcP.symm
              have hcQ_ne : ((Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y)).card : ℝ) ≠ 0 := by
                intro h0; rw [h0, zero_mul] at hcQ; exact (by positivity : (0 : ℝ) < (mQ.factorial : ℝ)).ne' hcQ.symm
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [div_self (mul_ne_zero hcP_ne hcQ_ne), mul_one]
            rw [hlhs_eq, h1]
            simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, sum_prodProb, mul_one]
          · intro hmP hmQ
            rw [htsum_eq_fin]
            have h1 := hfiber_gen (fun x x' =>
              φ (fun r : Fin n => x ⟨r.1, lt_of_lt_of_le r.2 hmP⟩)
                (fun r : Fin n => x' ⟨r.1, lt_of_lt_of_le r.2 hmQ⟩))
            have hlhs_eq :
                (∑ y ∈ box.filter (fun y => NP y = mP ∧ NQ y = mQ), pPois y * ψ y) =
                ∑ y ∈ box.filter (fun y => NP y = mP ∧ NQ y = mQ),
                  pPois y *
                    ((∑ x ∈ Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y),
                      ∑ x' ∈ Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y),
                        φ (fun r : Fin n => x ⟨r.1, lt_of_lt_of_le r.2 hmP⟩)
                          (fun r : Fin n => x' ⟨r.1, lt_of_lt_of_le r.2 hmQ⟩)) /
                     (((Finset.univ.filter (fun x : Fin mP → Fin k => (∀ r, (x r).1 < 2 * h) ∧ histOf x = histP y)).card : ℝ) *
                      ((Finset.univ.filter (fun x' : Fin mQ → Fin k => (∀ r, (x' r).1 < 2 * h) ∧ histOf x' = histQ y)).card : ℝ))) := by
              refine Finset.sum_congr rfl fun y hy => ?_
              rcases (Finset.mem_filter.mp hy).2 with ⟨hNP, hNQ⟩
              simp only [ψ]
              have hok : n ≤ NP y ∧ n ≤ NQ y := ⟨by omega, by omega⟩
              rw [dite_eq_left hok]
              subst hNP; subst hNQ; rfl
            rw [hlhs_eq, h1]
            congr 1
            -- Marginalize out the unused coordinates `mP - n` and `mQ - n`!
            have hmarg : ∀ (P : Dist k) (m : ℕ) (hm : n ≤ m) (g : (Fin n → Fin k) → ℝ),
                ∑ x : Fin m → Fin k, prodProb P x * g (fun r : Fin n => x ⟨r.1, lt_of_lt_of_le r.2 hm⟩) =
                ∑ x : Fin n → Fin k, prodProb P x * g x := by
              intro P m hm g
              let e : (Fin m → Fin k) ≃ (Fin n → Fin k) × (Fin (m - n) → Fin k) :=
                { toFun := fun x => (fun r => x ⟨r.1, lt_of_lt_of_le r.2 hm⟩, fun r => x ⟨n + r.1, by omega⟩)
                  invFun := fun p r => if hr : r.1 < n then p.1 ⟨r.1, hr⟩ else p.2 ⟨r.1 - n, by omega⟩
                  left_inv := fun x => by
                    funext r; dsimp only; split_ifs with hr
                    · rfl
                    · exact congrArg x (Fin.ext (by dsimp only; omega))
                  right_inv := fun p => by
                    rcases p with ⟨a, c⟩; ext r
                    · simp [r.2]
                    · have hnot : ¬ (n + r.1 < n) := by omega
                      simp [hnot] }
              rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun x1 _ => ?_
              have hprod_split : ∀ x2 : Fin (m - n) → Fin k,
                  prodProb P (e.symm (x1, x2)) = prodProb P x1 * prodProb P x2 := by
                intro x2
                unfold prodProb
                let eFin : Fin m ≃ Fin n ⊕ Fin (m - n) :=
                  { toFun := fun r => if hr : r.1 < n then Sum.inl ⟨r.1, hr⟩ else Sum.inr ⟨r.1 - n, by omega⟩
                    invFun := Sum.elim (fun r => ⟨r.1, lt_of_lt_of_le r.2 hm⟩) (fun r => ⟨n + r.1, by omega⟩)
                    left_inv := fun r => by
                      dsimp only; split_ifs with hr
                      · rfl
                      · exact Fin.ext (by simp only [Sum.elim_inr]; omega)
                    right_inv := fun s => by cases s with | inl r => simp [r.2] | inr r => simp [show ¬ (n + r.1 < n) by omega] }
                rw [← Equiv.prod_comp eFin.symm, Fintype.prod_sum_type]
                congr 1
                · refine Finset.prod_congr rfl fun r _ => by simp [e, eFin, r.2]
                · refine Finset.prod_congr rfl fun r _ => by simp [e, eFin, show ¬ (n + r.1 < n) by omega]
              have hg_eq : ∀ x2 : Fin (m - n) → Fin k,
                  (fun r : Fin n => e.symm (x1, x2) ⟨r.1, lt_of_lt_of_le r.2 hm⟩) = x1 := by
                intro x2; funext r; simp [e, r.2]
              simp_rw [hprod_split, hg_eq]
              calc
                ∑ x2 : Fin (m - n) → Fin k, prodProb P x1 * prodProb P x2 * g x1
                  = prodProb P x1 * g x1 * ∑ x2 : Fin (m - n) → Fin k, prodProb P x2 := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => by ring
                _ = prodProb P x1 * g x1 := by rw [sum_prodProb, mul_one]
            rw [hacc_eq (Ptilde ω) (Qtilde b ω)]
            have hinner : ∀ x : Fin mP → Fin k,
                ∑ x' : Fin mQ → Fin k, prodProb (Ptilde ω) x * prodProb (Qtilde b ω) x' *
                  φ (fun r => x ⟨r.1, lt_of_lt_of_le r.2 hmP⟩) (fun r => x' ⟨r.1, lt_of_lt_of_le r.2 hmQ⟩) =
                prodProb (Ptilde ω) x * ∑ x' : Fin n → Fin k, prodProb (Qtilde b ω) x' *
                  φ (fun r => x ⟨r.1, lt_of_lt_of_le r.2 hmP⟩) x' := by
              intro x
              rw [← hmarg (Qtilde b ω) mQ hmQ (fun y => φ (fun r => x ⟨r.1, lt_of_lt_of_le r.2 hmP⟩) y), Finset.mul_sum]
              refine Finset.sum_congr rfl fun x' _ => by ring
            simp_rw [hinner]
            rw [hmarg (Ptilde ω) mP hmP (fun x => ∑ x' : Fin n → Fin k, prodProb (Qtilde b ω) x' * φ x x')]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ => by ring
        -- Now sum `hfiber_sum` over `(mP, mQ) : ℕ × ℕ`!
        have htsum_fiber : ∀ (g : (Fin h → Fin 4 → ℕ) → ℝ), (∀ y, 0 ≤ g y) → Summable g →
            (∑' y, g y) = ∑' p : ℕ × ℕ, ∑' y, if NP y = p.1 ∧ NQ y = p.2 then g y else 0 := by
          intro g hg0 hg_sum
          let e : (Fin h → Fin 4 → ℕ) ≃ Σ p : ℕ × ℕ, { y : Fin h → Fin 4 → ℕ // NP y = p.1 ∧ NQ y = p.2 } :=
            { toFun := fun y => ⟨(NP y, NQ y), ⟨y, rfl, rfl⟩⟩
              invFun := fun s => s.2.1
              left_inv := fun _ => rfl
              right_inv := fun ⟨⟨m1, m2⟩, ⟨y, h1, h2⟩⟩ => by cases h1; cases h2; rfl }
          rw [← e.symm.tsum_eq]
          change (∑' c : Σ p : ℕ × ℕ, { y : Fin h → Fin 4 → ℕ // NP y = p.1 ∧ NQ y = p.2 }, (g ∘ e.symm) c) = _
          rw [Summable.tsum_sigma' (by intro p; exact (hg_sum.comp_injective Subtype.val_injective)) (e.symm.summable_iff.mpr hg_sum)]
          congr 1; funext p
          change (∑' c : { y : Fin h → Fin 4 → ℕ // NP y = p.1 ∧ NQ y = p.2 }, g c.1) = _
          exact (tsum_subtype ({ y : Fin h → Fin 4 → ℕ | NP y = p.1 ∧ NQ y = p.2 }) g).trans
            (tsum_congr fun y => by simp [Set.indicator])
        -- Bound `pShort ≤ Pr[N_P < n] + Pr[N_Q < n] ≤ 2 / 100`
        set pShort : ℝ := ∑' y, if n ≤ NP y ∧ n ≤ NQ y then 0 else pPois y
        have hpShort_sum : Summable (fun y => if n ≤ NP y ∧ n ≤ NQ y then 0 else pPois y) :=
          Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact le_rfl; exact hpPois_nn y])
            (fun y => by split_ifs <;> [exact hpPois_nn y; exact le_rfl]) hpPois_has.summable
        have hpShort_eq : pShort = ∑' p : ℕ × ℕ, if n ≤ p.1 ∧ n ≤ p.2 then 0 else
            poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2 := by
          simp only [pShort]
          rw [htsum_fiber _ (fun y => by split_ifs <;> [exact le_rfl; exact hpPois_nn y]) hpShort_sum]
          congr 1; funext ⟨mP, mQ⟩
          by_cases hok : n ≤ mP ∧ n ≤ mQ
          · rw [if_pos hok]
            have : (fun y => if NP y = mP ∧ NQ y = mQ then (if n ≤ NP y ∧ n ≤ NQ y then (0 : ℝ) else pPois y) else 0) =
                fun _ => 0 := by
              funext y; split_ifs with h1 h2
              · rfl
              · exact absurd ⟨h1.1 ▸ hok.1, h1.2 ▸ hok.2⟩ h2
              · rfl
            rw [this, tsum_zero]
          · rw [if_neg hok, ← (hfiber_sum mP mQ).1]
            congr 1; funext y; split_ifs with h1 h2
            · dsimp only at h1; exact absurd ⟨h1.1 ▸ h2.1, h1.2 ▸ h2.2⟩ hok
            · rfl
            · rfl
        have hpShort_le : pShort ≤ 2 / 100 := by
          rw [hpShort_eq]
          have h2tL : 0 < 2 * t * Lval ω := by positivity
          have hn_lt : (n : ℝ) < 2 * t * Lval ω := by nlinarith [hL_ge1 ω]
          have hcheb := pois_lower_tail_chebyshev h2tL hn_lt
          -- `2 * t * L / (2 * t * L - n)^2 ≤ 2 * t * L / ((2 L - 1) t)^2 ≤ 2 / t ≤ 1 / 100`
          have hcheb_le : 2 * t * Lval ω / (2 * t * Lval ω - (n : ℝ)) ^ 2 ≤ 1 / 100 := by
            have h1 : (2 * Lval ω - 1) * t ≤ 2 * t * Lval ω - (n : ℝ) := by nlinarith
            have h2L1_pos : 0 < 2 * Lval ω - 1 := by linarith [hL_ge1 ω]
            have hsq : ((2 * Lval ω - 1) * t) ^ 2 ≤ (2 * t * Lval ω - (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
            have hmono_L : Lval ω ≤ (2 * Lval ω - 1) ^ 2 := by nlinarith [hL_ge1 ω]
            calc
              2 * t * Lval ω / (2 * t * Lval ω - (n : ℝ)) ^ 2
                ≤ 2 * t * Lval ω / ((2 * Lval ω - 1) * t) ^ 2 :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
              _ = (2 / t) * (Lval ω / (2 * Lval ω - 1) ^ 2) := by field_simp [ht_pos.ne', h2L1_pos.ne']
              _ ≤ (2 / t) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hmono_L) (by positivity)
              _ ≤ 1 / 100 := by rw [mul_one, div_le_iff₀ ht_pos]; linarith
          have hpois_prod := hasSum_prod_mul (hasSum_poisPMF (2 * t * Lval ω)) (hasSum_poisPMF (2 * t * Lval ω))
            (poisPMF_nonneg h2tL.le) (poisPMF_nonneg h2tL.le)
          have hs1 : Summable (fun p : ℕ × ℕ => if p.1 < n then poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2 else 0) :=
            Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact mul_nonneg (poisPMF_nonneg h2tL.le _) (poisPMF_nonneg h2tL.le _); exact le_rfl])
              (fun p => by split_ifs <;> [exact le_rfl; exact mul_nonneg (poisPMF_nonneg h2tL.le _) (poisPMF_nonneg h2tL.le _)]) hpois_prod.summable
          have hs2 : Summable (fun p : ℕ × ℕ => if p.2 < n then poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2 else 0) :=
            Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact mul_nonneg (poisPMF_nonneg h2tL.le _) (poisPMF_nonneg h2tL.le _); exact le_rfl])
              (fun p => by split_ifs <;> [exact le_rfl; exact mul_nonneg (poisPMF_nonneg h2tL.le _) (poisPMF_nonneg h2tL.le _)]) hpois_prod.summable
          have hs0 : Summable (fun p : ℕ × ℕ => if n ≤ p.1 ∧ n ≤ p.2 then 0 else poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2) :=
            Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact le_rfl; exact mul_nonneg (poisPMF_nonneg h2tL.le _) (poisPMF_nonneg h2tL.le _)])
              (fun p => by split_ifs <;> [exact mul_nonneg (poisPMF_nonneg h2tL.le _) (poisPMF_nonneg h2tL.le _); exact le_rfl]) hpois_prod.summable
          have hle_union :
              (∑' p : ℕ × ℕ, if n ≤ p.1 ∧ n ≤ p.2 then 0 else poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2) ≤
              (∑' p : ℕ × ℕ, if p.1 < n then poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2 else 0) +
              (∑' p : ℕ × ℕ, if p.2 < n then poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2 else 0) := by
            rw [← Summable.tsum_add hs1 hs2]
            refine hs0.tsum_le_tsum (fun p => ?_) (hs1.add hs2)
            have hnn := mul_nonneg (poisPMF_nonneg h2tL.le p.1) (poisPMF_nonneg h2tL.le p.2)
            by_cases h1 : n ≤ p.1 <;> by_cases h2 : n ≤ p.2 <;> simp [h1, h2, not_le.mp, not_lt.mpr, hnn] <;> linarith
          let fTail : ℕ → ℝ := fun r => if r < n then poisPMF (2 * t * Lval ω) r else 0
          have hfTail_nn : ∀ r, 0 ≤ fTail r := fun r => by
            simp only [fTail]; split_ifs <;> [exact poisPMF_nonneg h2tL.le r; exact le_rfl]
          have hfTail_sum : Summable fTail :=
            Summable.of_nonneg_of_le hfTail_nn
              (fun r => by simp only [fTail]; split_ifs <;> [exact le_rfl; exact poisPMF_nonneg h2tL.le r])
              (summable_poisPMF (2 * t * Lval ω))
          have hsum1 : (∑' p : ℕ × ℕ, if p.1 < n then poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2 else 0) =
              ∑' r : ℕ, if r < n then poisPMF (2 * t * Lval ω) r else 0 := by
            have hprod1 := hasSum_prod_mul hfTail_sum.hasSum (hasSum_poisPMF (2 * t * Lval ω))
              hfTail_nn (poisPMF_nonneg h2tL.le)
            rw [mul_one] at hprod1
            exact (hprod1.congr_fun fun p => by simp only [fTail]; split_ifs <;> simp).tsum_eq
          have hsum2 : (∑' p : ℕ × ℕ, if p.2 < n then poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2 else 0) =
              ∑' r : ℕ, if r < n then poisPMF (2 * t * Lval ω) r else 0 := by
            have hprod2 := hasSum_prod_mul (hasSum_poisPMF (2 * t * Lval ω)) hfTail_sum.hasSum
              (poisPMF_nonneg h2tL.le) hfTail_nn
            rw [one_mul] at hprod2
            exact (hprod2.congr_fun fun p => by simp only [fTail]; split_ifs <;> simp).tsum_eq
          linarith [hle_union, hsum1, hsum2, hcheb, hcheb_le]
        -- Finally evaluate `∑' y, pPois y * ψ y = (1 - pShort) * acceptProb + pShort`
        have hψ_eval : (∑' y, pPois y * ψ y) =
            (1 - pShort) * π.acceptProb (Ptilde ω) (Qtilde b ω) + pShort := by
          have hgood_sum : Summable (fun y => if n ≤ NP y ∧ n ≤ NQ y then pPois y * ψ y else 0) :=
            Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact mul_nonneg (hpPois_nn y) (hψ_nn y); exact le_rfl])
              (fun y => by split_ifs <;> [exact mul_le_of_le_one_right (hpPois_nn y) (hψ_le1 y); exact hpPois_nn y])
              hpPois_has.summable
          have hsplit : (∑' y, pPois y * ψ y) =
              (∑' y, if n ≤ NP y ∧ n ≤ NQ y then pPois y * ψ y else 0) + pShort := by
            rw [← Summable.tsum_add hgood_sum hpShort_sum]
            congr 1; funext y
            by_cases hok : n ≤ NP y ∧ n ≤ NQ y
            · simp [hok]
            · simp [hok, ψ]
          rw [hsplit]
          congr 1
          rw [htsum_fiber _ (fun y => by split_ifs <;> [exact mul_nonneg (hpPois_nn y) (hψ_nn y); exact le_rfl]) hgood_sum]
          have hgood_p : (∑' p : ℕ × ℕ, ∑' y, if NP y = p.1 ∧ NQ y = p.2 then
                (if n ≤ NP y ∧ n ≤ NQ y then pPois y * ψ y else 0) else 0) =
              ∑' p : ℕ × ℕ, (if n ≤ p.1 ∧ n ≤ p.2 then
                poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2 else 0) *
                π.acceptProb (Ptilde ω) (Qtilde b ω) := by
            congr 1; funext ⟨mP, mQ⟩
            by_cases hok : n ≤ mP ∧ n ≤ mQ
            · rw [if_pos hok, ← (hfiber_sum mP mQ).2 hok.1 hok.2]
              congr 1; funext y; split_ifs with h1 h2
              · rfl
              · exact absurd ⟨h1.1 ▸ hok.1, h1.2 ▸ hok.2⟩ h2
              · rfl
            · rw [if_neg hok, zero_mul]
              have : (fun y => if NP y = mP ∧ NQ y = mQ then (if n ≤ NP y ∧ n ≤ NQ y then pPois y * ψ y else 0) else 0) =
                  fun _ => 0 := by
                funext y; split_ifs with h1 h2
                · exact absurd ⟨h1.1 ▸ h2.1, h1.2 ▸ h2.2⟩ hok
                · rfl
                · rfl
              rw [this, tsum_zero]
          rw [hgood_p, tsum_mul_right]
          congr 1
          have h2tL : 0 < 2 * t * Lval ω := by positivity
          have hpois_prod := hasSum_prod_mul (hasSum_poisPMF (2 * t * Lval ω)) (hasSum_poisPMF (2 * t * Lval ω))
            (poisPMF_nonneg h2tL.le) (poisPMF_nonneg h2tL.le)
          rw [mul_one] at hpois_prod
          have hg1 : Summable (fun p : ℕ × ℕ => if n ≤ p.1 ∧ n ≤ p.2 then poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2 else 0) :=
            Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact mul_nonneg (poisPMF_nonneg h2tL.le _) (poisPMF_nonneg h2tL.le _); exact le_rfl])
              (fun p => by split_ifs <;> [exact le_rfl; exact mul_nonneg (poisPMF_nonneg h2tL.le _) (poisPMF_nonneg h2tL.le _)]) hpois_prod.summable
          have hs0 : Summable (fun p : ℕ × ℕ => if n ≤ p.1 ∧ n ≤ p.2 then 0 else poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2) :=
            Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact le_rfl; exact mul_nonneg (poisPMF_nonneg h2tL.le _) (poisPMF_nonneg h2tL.le _)])
              (fun p => by split_ifs <;> [exact mul_nonneg (poisPMF_nonneg h2tL.le _) (poisPMF_nonneg h2tL.le _); exact le_rfl]) hpois_prod.summable
          have hadd := Summable.tsum_add hg1 hs0
          have hsum_all : (∑' p : ℕ × ℕ, ((if n ≤ p.1 ∧ n ≤ p.2 then poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2 else 0) +
              (if n ≤ p.1 ∧ n ≤ p.2 then 0 else poisPMF (2 * t * Lval ω) p.1 * poisPMF (2 * t * Lval ω) p.2))) = 1 := by
            rw [← hpois_prod.tsum_eq]; congr 1; funext p; split_ifs <;> ring
          rw [hpShort_eq]; linarith
        exact ⟨hpPois_has, hpShort_le, hψ_eval⟩
      -- Average `hreal_eval` over `ω` to get `∑' y, mixP0 y * ψ y ≥ 2/3 - 0.02` and `∑' y, mixP1 y * ψ y ≤ 1/3 + 0.03`!
      have hmixP0_acc : (2 / 3 : ℝ) - 2 / 100 ≤ ∑' y, mixP0 y * ψ y := by
        have hrew : (fun y => mixP0 y * ψ y) =
            fun y => ∑ ω : Fin h → Bool × Bool, priorW ω * ((∏ i : Fin h, pois4 (pairMean false (ω i)) (y i)) * ψ y) := by
          funext y
          have h := hmixP_mix false y; simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [h, Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hrew, Summable.tsum_finsetSum (fun ω _ =>
          (Summable.of_nonneg_of_le
            (fun y => mul_nonneg (Finset.prod_nonneg fun i _ => pois4_nonneg (hpairMean_nn false (ω i)) (y i)) (hψ_nn y))
            (fun y => mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => pois4_nonneg (hpairMean_nn false (ω i)) (y i)) (hψ_le1 y))
            (hreal_eval false ω).1.summable).mul_left (priorW ω))]
        have hterm : ∀ ω, ((2 / 3 : ℝ) - 2 / 100) * priorW ω ≤
            ∑' y, priorW ω * ((∏ i : Fin h, pois4 (pairMean false (ω i)) (y i)) * ψ y) := by
          intro ω
          rw [tsum_mul_left, (hreal_eval false ω).2.2, hH0_eq ω]
          have hacc := hvalid.1 (Ptilde ω)
          have hacc_le1 : π.acceptProb (Ptilde ω) (Ptilde ω) ≤ 1 := by
            rw [hacc_eq]
            calc _ ≤ ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k, prodProb (Ptilde ω) x * prodProb (Ptilde ω) y :=
                Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
                  mul_le_of_le_one_right (mul_nonneg (prodProb_nonneg _ _) (prodProb_nonneg _ _)) (hφ_le1 x y)
              _ = 1 := by rw [← Finset.sum_mul_sum, sum_prodProb (Ptilde ω), mul_one]
          have hs := (hreal_eval false ω).2.1
          have hs0 : 0 ≤ ∑' y, if n ≤ NP y ∧ n ≤ NQ y then 0 else ∏ i : Fin h, pois4 (pairMean false (ω i)) (y i) :=
            tsum_nonneg fun y => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun i _ => pois4_nonneg (hpairMean_nn false (ω i)) (y i)]
          have hlb : (2 / 3 : ℝ) - 2 / 100 ≤
              (1 - ∑' y, if n ≤ NP y ∧ n ≤ NQ y then 0 else ∏ i : Fin h, pois4 (pairMean false (ω i)) (y i)) *
                π.acceptProb (Ptilde ω) (Ptilde ω) +
              ∑' y, if n ≤ NP y ∧ n ≤ NQ y then 0 else ∏ i : Fin h, pois4 (pairMean false (ω i)) (y i) := by
            nlinarith
          nlinarith [hprior_nn ω]
        calc
          (2 / 3 : ℝ) - 2 / 100 = ∑ ω : Fin h → Bool × Bool, ((2 / 3 : ℝ) - 2 / 100) * priorW ω := by
            rw [← Finset.mul_sum, hprior_sum, mul_one]
          _ ≤ _ := Finset.sum_le_sum fun ω _ => hterm ω
      have hmixP1_acc : (∑' y, mixP1 y * ψ y) ≤ (1 / 3 : ℝ) + 3 / 100 := by
        have hrew : (fun y => mixP1 y * ψ y) =
            fun y => ∑ ω : Fin h → Bool × Bool, priorW ω * ((∏ i : Fin h, pois4 (pairMean true (ω i)) (y i)) * ψ y) := by
          funext y
          have h := hmixP_mix true y; simp only [↓reduceIte] at h
          rw [h, Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hrew, Summable.tsum_finsetSum (fun ω _ =>
          (Summable.of_nonneg_of_le
            (fun y => mul_nonneg (Finset.prod_nonneg fun i _ => pois4_nonneg (hpairMean_nn true (ω i)) (y i)) (hψ_nn y))
            (fun y => mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => pois4_nonneg (hpairMean_nn true (ω i)) (y i)) (hψ_le1 y))
            (hreal_eval true ω).1.summable).mul_left (priorW ω))]
        have hterm : ∀ ω,
            (∑' y, priorW ω * ((∏ i : Fin h, pois4 (pairMean true (ω i)) (y i)) * ψ y)) ≤
            priorW ω * ((1 / 3 : ℝ) + 2 / 100 + if δ / 10 < (J ω : ℝ) / t then 1 else 0) := by
          intro ω
          rw [tsum_mul_left, (hreal_eval true ω).2.2]
          apply mul_le_mul_of_nonneg_left _ (hprior_nn ω)
          have hs := (hreal_eval true ω).2.1
          have hs0 : 0 ≤ ∑' y, if n ≤ NP y ∧ n ≤ NQ y then 0 else ∏ i : Fin h, pois4 (pairMean true (ω i)) (y i) :=
            tsum_nonneg fun y => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun i _ => pois4_nonneg (hpairMean_nn true (ω i)) (y i)]
          have hacc_nn : 0 ≤ π.acceptProb (Ptilde ω) (Qtilde true ω) := by
            rw [hacc_eq]
            exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
              mul_nonneg (mul_nonneg (prodProb_nonneg _ _) (prodProb_nonneg _ _)) (hφ_nn x y)
          have hacc_le1 : π.acceptProb (Ptilde ω) (Qtilde true ω) ≤ 1 := by
            rw [hacc_eq]
            calc _ ≤ ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k, prodProb (Ptilde ω) x * prodProb (Qtilde true ω) y :=
                Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
                  mul_le_of_le_one_right (mul_nonneg (prodProb_nonneg _ _) (prodProb_nonneg _ _)) (hφ_le1 x y)
              _ = 1 := by rw [← Finset.sum_mul_sum, sum_prodProb (Ptilde ω), sum_prodProb (Qtilde true ω), mul_one]
          by_cases hbad : δ / 10 < (J ω : ℝ) / t
          · rw [if_pos hbad]; nlinarith
          · rw [if_neg hbad, add_zero]
            have hgood : (J ω : ℝ) / t ≤ δ / 10 := not_lt.mp hbad
            have htv_ge : ε ≤ tvDist (Ptilde ω) (Qtilde true ω) := by
              have h1 := hH1_tv ω
              have h2 : α * (1 - δ / 10) ≤ α * (1 - (J ω : ℝ) / t) :=
                mul_le_mul_of_nonneg_left (by linarith) hα0.le
              have h3 : ε ≤ α * (1 - δ / 10) := by
                by_cases hεhalf : ε ≤ 1 / 2
                · have hαeq : α = 2 * ε := min_eq_left (by linarith)
                  rw [hαeq]; nlinarith
                · have hαeq : α = 1 := min_eq_right (by linarith)
                  rw [hαeq]; simp only [δ]; linarith
              linarith
            have hacc := hvalid.2 (Ptilde ω) (Qtilde true ω) htv_ge
            nlinarith
        calc
          _ ≤ ∑ ω : Fin h → Bool × Bool, priorW ω * ((1 / 3 : ℝ) + 2 / 100 + if δ / 10 < (J ω : ℝ) / t then 1 else 0) :=
            Finset.sum_le_sum fun ω _ => hterm ω
          _ = ((1 / 3 : ℝ) + 2 / 100) * (∑ ω, priorW ω) +
              ∑ ω ∈ Finset.univ.filter (fun ω : Fin h → Bool × Bool => δ / 10 < (J ω : ℝ) / t), priorW ω := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_filter]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          _ ≤ (1 / 3 : ℝ) + 3 / 100 := by rw [hprior_sum, mul_one]; linarith [hmarkov]
      -- Combine `hmixP0_acc` and `hmixP1_acc` to get `TV(mixP1, mixP0) ≥ 1/3 - 0.05 > 1/4`, contradicting `htv_lt`!
      have htv_ge : (1 / 3 : ℝ) - 5 / 100 ≤ (1 / 2 : ℝ) * ∑' y, |mixP1 y - mixP0 y| := by
        have hs0 : Summable (fun y => mixP0 y * ψ y) :=
          Summable.of_nonneg_of_le (fun y => mul_nonneg (hmixP0_pos y).le (hψ_nn y))
            (fun y => mul_le_of_le_one_right (hmixP0_pos y).le (hψ_le1 y)) hmixP0_has.summable
        have hs1 : Summable (fun y => mixP1 y * ψ y) :=
          Summable.of_nonneg_of_le (fun y => mul_nonneg (hmixP1_nn y) (hψ_nn y))
            (fun y => mul_le_of_le_one_right (hmixP1_nn y) (hψ_le1 y)) hmixP1_has.summable
        have habs_sum : Summable (fun y => |mixP1 y - mixP0 y|) :=
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
            (fun y => by calc |mixP1 y - mixP0 y| ≤ |mixP1 y| + |mixP0 y| := abs_sub _ _
                          _ = mixP1 y + mixP0 y := by rw [abs_of_nonneg (hmixP1_nn y), abs_of_pos (hmixP0_pos y)])
            (hmixP1_has.summable.add hmixP0_has.summable)
        have hdiff_sum : HasSum (fun y => mixP0 y - mixP1 y) 0 := by simpa using hmixP0_has.sub hmixP1_has
        have h2ψ : (∑' y, (mixP0 y - mixP1 y) * (2 * ψ y - 1)) ≤ ∑' y, |mixP1 y - mixP0 y| := by
          have hs_lhs : Summable (fun y => (mixP0 y - mixP1 y) * (2 * ψ y - 1)) := by
            have h := ((hs0.sub hs1).mul_left 2).sub hdiff_sum.summable
            exact h.congr fun y => by ring
          refine hs_lhs.tsum_le_tsum (fun y => ?_) habs_sum
          have habs_2ψ : |2 * ψ y - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hψ_nn y], by linarith [hψ_le1 y]⟩
          calc
            (mixP0 y - mixP1 y) * (2 * ψ y - 1) ≤ |(mixP0 y - mixP1 y) * (2 * ψ y - 1)| := le_abs_self _
            _ = |mixP0 y - mixP1 y| * |2 * ψ y - 1| := abs_mul _ _
            _ ≤ |mixP0 y - mixP1 y| * 1 := mul_le_mul_of_nonneg_left habs_2ψ (abs_nonneg _)
            _ = |mixP1 y - mixP0 y| := by rw [mul_one, abs_sub_comm]
        have hrew : (∑' y, (mixP0 y - mixP1 y) * (2 * ψ y - 1)) =
            2 * ((∑' y, mixP0 y * ψ y) - (∑' y, mixP1 y * ψ y)) := by
          have h1 : (fun y => (mixP0 y - mixP1 y) * (2 * ψ y - 1)) =
              fun y => 2 * (mixP0 y * ψ y - mixP1 y * ψ y) - (mixP0 y - mixP1 y) := by funext y; ring
          rw [h1, Summable.tsum_sub ((hs0.sub hs1).mul_left 2) hdiff_sum.summable,
              tsum_mul_left, Summable.tsum_sub hs0 hs1, hdiff_sum.tsum_eq, sub_zero]
        linarith [h2ψ, hrew, hmixP0_acc, hmixP1_acc]
      linarith

end InfoTheory.PaperProofs.CommConstrainedClosenessTesting
