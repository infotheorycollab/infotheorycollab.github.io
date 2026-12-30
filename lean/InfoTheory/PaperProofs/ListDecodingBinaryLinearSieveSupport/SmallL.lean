import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.ProjGap
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.SmallerRankProp

/-!
# Section VII: Exact Analysis for Binary List Sizes `L = 2` and `L = 3`

Formalizes **Proposition 4 (`prop:small-L`)**:
For scalar binary linear codes (`q = 2`, `U = ⊤ ≤ Fin 1 → 𝔽`, `b = d = 1`):
1. `L = 2` (`t = 3`, `r = 2`), `p ∈ (0, 1/4)`:
   - `P(z) = 1 + 3 z`, unique saddle `z₃ = p / (1 - 3 p) ∈ (0, 1)`,
   - `H = h₂(3 p) + 3 p log₂ 3 ∈ (0, 2)`,
   - strict projection gap `f(V) > (dim V / 2) H` for every proper nonzero `V < E`,
   - no feasible lists of affine rank `< 2`.
2. `L = 3` (`t = 4`, `r = 3`), `p ∈ (0, 5/16)`:
   - `P(z) = 1 + 4 z + 3 z^2`, unique saddle `z₄ ∈ (0, 1)` with `H ∈ (0, 3)`,
   - strict projection gap `f(V) > (dim V / 3) H` for every proper nonzero `V < E`,
   - affine-plane exclusion: `h₂(2 p) + 2 p log₂ 3 < (2 / 3) H` and uniformly for
     `0 ≤ k ≤ K + C log₂ m`, `Pr[HasSmallerRankList (L := 3) U p C] ≤ C' * exp(-c' * m)`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section SmallL

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

/-- Helper: in any field `𝔽` with `Fintype.card 𝔽 = 2`, every element is `0` or `1`,
and `1 + 1 = 0`. -/
private lemma card2_zero_or_one (hq2 : Fintype.card 𝔽 = 2) (a : 𝔽) : a = 0 ∨ a = 1 := by
  have hcard : ({(0 : 𝔽), 1} : Finset 𝔽).card = 2 := Finset.card_pair zero_ne_one
  have huniv : ({(0 : 𝔽), 1} : Finset 𝔽) = univ := Finset.eq_univ_of_card _ (by rw [hcard, hq2])
  have hmem : a ∈ ({(0 : 𝔽), 1} : Finset 𝔽) := by rw [huniv]; exact mem_univ a
  simpa using hmem

private lemma card2_one_add_one (hq2 : Fintype.card 𝔽 = 2) : (1 : 𝔽) + 1 = 0 := by
  rcases card2_zero_or_one hq2 ((1 : 𝔽) + 1) with h0 | h1
  · exact h0
  · exfalso; exact one_ne_zero (add_right_cancel (h1.trans (zero_add (1 : 𝔽)).symm))

private lemma quotDEquiv_symm_eq {b L : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (w : Fin L → U) :
    (quotDEquiv U L).symm w = Submodule.Quotient.mk (Fin.snoc (α := fun _ => U) w 0) := by
  apply (quotDEquiv U L).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  symm
  change Fin.snoc (α := fun _ => U) w 0 i.castSucc - Fin.snoc (α := fun _ => U) w 0 (Fin.last L) = w i
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Helper: binary entropy `qEntropy 2 q` equals `discEntropy 2` of any Bernoulli(q) distribution
on `Fin 1 → 𝔽` (with `|𝔽| = 2`). -/
private lemma discEntropy_bern_eq_qEntropy2 (hq2 : Fintype.card 𝔽 = 2)
    {P : (Fin 1 → 𝔽) → ℝ} (_hP : IsProbDist P) {q_prob : ℝ}
    (hq_eq : P (fun _ => 1) = q_prob) (h0_eq : P 0 = 1 - q_prob) :
    discEntropy (Fintype.card 𝔽) P = qEntropy 2 q_prob := by
  rw [hq2, discEntropy_eq_natEntropy_div]
  unfold natEntropy qEntropy logq
  have huniv : (univ : Finset (Fin 1 → 𝔽)) = {0, fun _ => 1} := by
    ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    rcases card2_zero_or_one hq2 (x 0) with h0 | h1
    · left; funext i; fin_cases i; exact h0
    · right; funext i; fin_cases i; exact h1
  have hne : (0 : Fin 1 → 𝔽) ≠ (fun _ => 1) := by
    intro h; exact zero_ne_one (congr_fun h 0)
  rw [huniv, Finset.sum_pair hne, h0_eq, hq_eq]
  have h2m1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [h2m1, Real.log_one, zero_div, mul_zero]
  have hlog2 : Real.log ((2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]; ring

/-- Helper: `qEntropy 2` is strictly concave on `(0, 1)` and symmetric around `1/2`, so
if `0 < a < b < 1 - a`, then `qEntropy 2 a < qEntropy 2 b`. -/
private lemma qEntropy2_lt_of_between {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb : b < 1 - a) :
    qEntropy 2 a < qEntropy 2 b := by
  have h1m2a : 0 < 1 - 2 * a := by linarith
  let t : ℝ := (1 - a - b) / (1 - 2 * a)
  have ht0 : 0 < t := div_pos (by linarith) h1m2a
  have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one h1m2a]; linarith
  have hb_eq : b = t * a + (1 - t) * (1 - a) := by
    dsimp only [t]
    rw [one_sub_div h1m2a.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h1m2a.ne']
    ring
  let w : Bool → ℝ := fun i => if i then t else 1 - t
  let P : Bool → Bool → ℝ := fun i x => if i then (if x then a else 1 - a) else (if x then 1 - a else a)
  have hw : IsProbDist w := ⟨fun i => by cases i <;> simp [w] <;> linarith, by simp [w]⟩
  have hP : ∀ i, IsProbDist (P i) := fun i =>
    ⟨fun x => by cases i <;> cases x <;> simp [P] <;> linarith, by cases i <;> simp [P]⟩
  have hne : P true ≠ P false := by
    intro h; have := congr_fun h true; simp [P] at this; linarith
  have hPbar_pos : ∀ x : Bool, 0 < ∑ i : Bool, w i * P i x := fun x => by
    cases x <;> simp only [Fintype.sum_bool, w, P, ↓reduceIte, Bool.false_eq_true] <;> linarith [hb_eq]
  have hsc := natEntropy_strict_concave hw hP (i₁ := true) (i₂ := false)
    (by simp [w, ht0]) (by simp [w]; linarith) hne hPbar_pos
  have h2m1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  have hlog2 : Real.log ((2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hEP : natEntropy (P true) = Real.log ((2 : ℕ) : ℝ) * qEntropy 2 a := by
    unfold natEntropy qEntropy logq
    simp only [Fintype.sum_bool, P, ↓reduceIte, Bool.false_eq_true, h2m1,
      Real.log_one, zero_div, mul_zero, add_zero]
    field_simp [hlog2]; ring
  have hEQ : natEntropy (P false) = Real.log ((2 : ℕ) : ℝ) * qEntropy 2 a := by
    unfold natEntropy qEntropy logq
    simp only [Fintype.sum_bool, P, ↓reduceIte, Bool.false_eq_true, h2m1,
      Real.log_one, zero_div, mul_zero, add_zero]
    field_simp [hlog2]; ring
  have hEmix : natEntropy (fun x => ∑ i : Bool, w i * P i x) = Real.log ((2 : ℕ) : ℝ) * qEntropy 2 b := by
    unfold natEntropy qEntropy logq
    simp only [Fintype.sum_bool, w, P, ↓reduceIte, Bool.false_eq_true, h2m1,
      Real.log_one, zero_div, mul_zero, add_zero]
    have h1 : t * a + (1 - t) * (1 - a) = b := hb_eq.symm
    have h2 : t * (1 - a) + (1 - t) * a = 1 - b := by linarith
    rw [h1, h2]
    field_simp [hlog2]; ring
  rw [Fintype.sum_bool] at hsc
  simp only [w, ↓reduceIte, Bool.false_eq_true, hEP, hEQ, hEmix] at hsc
  have hlog2_pos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  nlinarith

/-- Helper: exact evaluation of `P_poly` for scalar binary `t = 3` (`L = 2`):
`P(z) = 1 + 3 z`. -/
lemma P_poly_binary_3 (hq2 : Fintype.card 𝔽 = 2) (z : ℝ) :
    P_poly (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) 3 z = 1 + 3 * z := by
  let U : Submodule 𝔽 (Fin 1 → 𝔽) := ⊤
  unfold P_poly
  rw [← Equiv.sum_comp (quotDEquiv U 2).symm.toEquiv (fun v => z ^ minorityCost v)]
  -- Explicitly compute `minorityCost ((quotDEquiv U 2).symm w)` for `w : Fin 2 → U`!
  have hcost_w : ∀ w : Fin 2 → U,
      minorityCost ((quotDEquiv U 2).symm w) =
        if (w 0).1 0 = 0 ∧ (w 1).1 0 = 0 then 0 else 1 := by
    intro w
    let x : Fin 3 → U := Fin.snoc (α := fun _ => U) w 0
    rw [quotDEquiv_symm_eq]
    change tupleMinorityCost (fun i : Fin 3 => (x i).1) = _
    rw [tupleMinorityCost_eq_sum_coord, Fin.sum_univ_one]
    have hcnt0 : (univ.filter fun i : Fin 3 => (x i).1 0 = 0).card =
        (if (w 0).1 0 = 0 then 1 else 0) + (if (w 1).1 0 = 0 then 1 else 0) + 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp [x, Fin.snoc]
    have hcnt1 : (univ.filter fun i : Fin 3 => (x i).1 0 = 1).card =
        (if (w 0).1 0 = 1 then 1 else 0) + (if (w 1).1 0 = 1 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp [x, Fin.snoc]
    have hsup : univ.sup' univ_nonempty (fun α : 𝔽 => (univ.filter fun i : Fin 3 => (x i).1 0 = α).card) =
        max (univ.filter fun i : Fin 3 => (x i).1 0 = 0).card
            (univ.filter fun i : Fin 3 => (x i).1 0 = 1).card := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro α _
        rcases card2_zero_or_one hq2 α with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le
          (Finset.le_sup' (fun α : 𝔽 => (univ.filter fun i : Fin 3 => (x i).1 0 = α).card) (mem_univ 0))
          (Finset.le_sup' (fun α : 𝔽 => (univ.filter fun i : Fin 3 => (x i).1 0 = α).card) (mem_univ 1))
    rw [hsup, hcnt0, hcnt1]
    rcases card2_zero_or_one hq2 ((w 0).1 0) with h0 | h0 <;>
    rcases card2_zero_or_one hq2 ((w 1).1 0) with h1 | h1 <;>
    simp [h0, h1]
  simp_rw [LinearEquiv.coe_toEquiv, hcost_w]
  -- Sum over the 4 elements of `Fin 2 → U`: `(0,0)` gives `1`, the other 3 give `z`!
  have hcardU : Fintype.card (Fin 2 → U) = 4 := by
    simp [U, Fintype.card_pi, hq2]
  have hzero_unique : (univ.filter fun w : Fin 2 → U => (w 0).1 0 = 0 ∧ (w 1).1 0 = 0) = {0} := by
    ext w; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h0, h1⟩; funext i; apply Subtype.ext; funext j; fin_cases i <;> fin_cases j <;> assumption
    · rintro rfl; simp
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin 2 → U))
      (fun w => (w 0).1 0 = 0 ∧ (w 1).1 0 = 0)]
  have hpart1 : ∑ w ∈ univ.filter (fun w : Fin 2 → U => (w 0).1 0 = 0 ∧ (w 1).1 0 = 0),
      z ^ (if (w 0).1 0 = 0 ∧ (w 1).1 0 = 0 then 0 else 1) = 1 := by
    rw [hzero_unique, Finset.sum_singleton]; simp
  have hpart2 : ∑ w ∈ univ.filter (fun w : Fin 2 → U => ¬ ((w 0).1 0 = 0 ∧ (w 1).1 0 = 0)),
      z ^ (if (w 0).1 0 = 0 ∧ (w 1).1 0 = 0 then 0 else 1) = 3 * z := by
    have hconst : ∀ w ∈ univ.filter (fun w : Fin 2 → U => ¬ ((w 0).1 0 = 0 ∧ (w 1).1 0 = 0)),
        z ^ (if (w 0).1 0 = 0 ∧ (w 1).1 0 = 0 then 0 else 1) = z := fun w hw => by
      simp [(mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 2 → U)))
      (p := fun w => (w 0).1 0 = 0 ∧ (w 1).1 0 = 0)
    rw [hzero_unique, Finset.card_singleton, Finset.card_univ, hcardU] at htot
    have h3 : (univ.filter fun w : Fin 2 → U => ¬ ((w 0).1 0 = 0 ∧ (w 1).1 0 = 0)).card = 3 := by omega
    rw [h3]; norm_num
  rw [hpart1, hpart2]

/-- Helper: exact evaluation of `P_poly` for scalar binary `t = 4` (`L = 3`):
`P(z) = 1 + 4 z + 3 z^2`. -/
lemma P_poly_binary_4 (hq2 : Fintype.card 𝔽 = 2) (z : ℝ) :
    P_poly (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) 4 z = 1 + 4 * z + 3 * z ^ 2 := by
  let U : Submodule 𝔽 (Fin 1 → 𝔽) := ⊤
  unfold P_poly
  rw [← Equiv.sum_comp (quotDEquiv U 3).symm.toEquiv (fun v => z ^ minorityCost v)]
  -- For `w : Fin 3 → U`, let `s = |{i : Fin 3 | (w i).1 0 = 1}| ∈ {0, 1, 2, 3}`:
  -- cost is `0` if `s = 0`, `1` if `s ∈ {1, 3}`, `2` if `s = 2`!
  have hcost_w : ∀ w : Fin 3 → U,
      minorityCost ((quotDEquiv U 3).symm w) =
        let s := (univ.filter fun i : Fin 3 => (w i).1 0 = 1).card
        if s = 0 then 0 else if s = 2 then 2 else 1 := by
    intro w
    let x : Fin 4 → U := Fin.snoc (α := fun _ => U) w 0
    rw [quotDEquiv_symm_eq]
    change tupleMinorityCost (fun i : Fin 4 => (x i).1) = _
    rw [tupleMinorityCost_eq_sum_coord, Fin.sum_univ_one]
    have hcnt0 : (univ.filter fun i : Fin 4 => (x i).1 0 = 0).card =
        (if (w 0).1 0 = 0 then 1 else 0) + (if (w 1).1 0 = 0 then 1 else 0) +
        (if (w 2).1 0 = 0 then 1 else 0) + 1 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp [x, Fin.snoc]; rfl
    have hcnt1 : (univ.filter fun i : Fin 4 => (x i).1 0 = 1).card =
        (if (w 0).1 0 = 1 then 1 else 0) + (if (w 1).1 0 = 1 then 1 else 0) +
        (if (w 2).1 0 = 1 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp [x, Fin.snoc]; rfl
    have hs_eq : (univ.filter fun i : Fin 3 => (w i).1 0 = 1).card =
        (if (w 0).1 0 = 1 then 1 else 0) + (if (w 1).1 0 = 1 then 1 else 0) +
        (if (w 2).1 0 = 1 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_three]
    have hsup : univ.sup' univ_nonempty (fun α : 𝔽 => (univ.filter fun i : Fin 4 => (x i).1 0 = α).card) =
        max (univ.filter fun i : Fin 4 => (x i).1 0 = 0).card
            (univ.filter fun i : Fin 4 => (x i).1 0 = 1).card := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro α _
        rcases card2_zero_or_one hq2 α with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le
          (Finset.le_sup' (fun α : 𝔽 => (univ.filter fun i : Fin 4 => (x i).1 0 = α).card) (mem_univ 0))
          (Finset.le_sup' (fun α : 𝔽 => (univ.filter fun i : Fin 4 => (x i).1 0 = α).card) (mem_univ 1))
    dsimp only
    rw [hsup, hcnt0, hcnt1, hs_eq]
    rcases card2_zero_or_one hq2 ((w 0).1 0) with h0 | h0 <;>
    rcases card2_zero_or_one hq2 ((w 1).1 0) with h1 | h1 <;>
    rcases card2_zero_or_one hq2 ((w 2).1 0) with h2 | h2 <;>
    simp [h0, h1, h2]
  simp_rw [LinearEquiv.coe_toEquiv, hcost_w]
  -- Biject `Fin 3 → U` with `Fin 3 → Bool` and evaluate the 8-term sum directly!
  let eU : Bool ≃ U :=
    { toFun := fun b => ⟨fun _ => if b then 1 else 0, Submodule.mem_top⟩
      invFun := fun u => decide (u.1 0 = 1)
      left_inv := fun b => by cases b <;> simp
      right_inv := fun u => by
        apply Subtype.ext; funext j; fin_cases j
        rcases card2_zero_or_one hq2 (u.1 0) with h | h <;> simp [h] }
  let e3 : (Fin 3 → Bool) ≃ (Fin 3 → U) := Equiv.piCongrRight fun _ => eU
  rw [← Equiv.sum_comp e3]
  have hrew : ∀ f : Fin 3 → Bool,
      (univ.filter fun i : Fin 3 => (e3 f i).1 0 = 1).card =
      (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0) := by
    intro f; rw [Finset.card_filter, Fin.sum_univ_three]
    have h1 : ∀ i : Fin 3, (if (e3 f i).1 0 = 1 then 1 else 0) = if f i then 1 else 0 := by
      intro i; simp only [e3, Equiv.piCongrRight_apply, eU, Equiv.coe_fn_mk]
      cases hfi : f i <;> simp [hfi, zero_ne_one]
    simp_rw [h1]
  simp_rw [hrew]
  -- Expand sum over `Fin 3 → Bool` via `Equiv.piFinThree` or `Fintype.sum_pi_type`!
  let e_trip : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun t i => match i with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2
      invFun := fun f => (f 0, f 1, f 2)
      left_inv := fun ⟨a, b, c⟩ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e_trip]
  simp [Fintype.sum_prod_type, e_trip]
  ring

/-- Helper: Strict unimodality inequality for Proposition 4(2) (eq. (52) in `main.tex`):
For every `z ∈ (0, 1)`, `(1 / 3) ln(1 + 4 z + 3 z^2) > (1 / 2) ln(1 + 3 z^{4/3})`. -/
lemma psi_pos_L3 {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (1 / 2 : ℝ) * Real.log (1 + 3 * z ^ ((4 : ℝ) / 3)) < (1 / 3 : ℝ) * Real.log (1 + 4 * z + 3 * z ^ 2) := by
  -- Change variables `x = z^{1/3} ∈ (0, 1)` so `z = x^3`, `z^{4/3} = x^4`, `z^2 = x^6`!
  -- Define `φ(x) = (1/3) ln(1 + 4 x^3 + 3 x^6) - (1/2) ln(1 + 3 x^4)` on `[0, 1]`.
  -- Then `φ(0) = 0`, `φ(1) = (1/3) ln 8 - (1/2) ln 4 = 0`, and
  -- `φ'(x) = (x^2 * (4 - 6 x + 6 x^3 - 12 x^4)) / ((1 + 4 x^3 + 3 x^6) * (1 + 3 x^4))`!
  let x : ℝ := z ^ ((1 : ℝ) / 3)
  have hx0 : 0 < x := Real.rpow_pos_of_pos hz0 _
  have hx1 : x < 1 := Real.rpow_lt_one hz0.le hz1 (by norm_num)
  have hx3 : x ^ 3 = z := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  have hx4 : x ^ 4 = z ^ ((4 : ℝ) / 3) := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  let φ : ℝ → ℝ := fun t => (1 / 3 : ℝ) * Real.log (1 + 4 * t ^ 3 + 3 * t ^ 6) -
    (1 / 2 : ℝ) * Real.log (1 + 3 * t ^ 4)
  suffices hφ_pos : 0 < φ x by
    dsimp only [φ] at hφ_pos
    have hx6 : x ^ 6 = z ^ 2 := by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hx3]
    rw [hx3, hx4, hx6] at hφ_pos
    linarith
  let g : ℝ → ℝ := fun t => 4 - 6 * t + 6 * t ^ 3 - 12 * t ^ 4
  have hden1_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + 4 * t ^ 3 + 3 * t ^ 6 := fun t ht => by
    have : 0 ≤ t := ht.1; positivity
  have hden2_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + 3 * t ^ 4 := fun t ht => by
    have : 0 ≤ t := ht.1; positivity
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (t ^ 2 * g t / ((1 + 4 * t ^ 3 + 3 * t ^ 6) * (1 + 3 * t ^ 4))) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s => 1 + 4 * s ^ 3 + 3 * s ^ 6) (12 * t ^ 2 + 18 * t ^ 5) t := by
      have h1 : HasDerivAt (fun s => 1 + 4 * s ^ 3) (4 * (3 * t ^ 2)) t := by
        simpa using ((hasDerivAt_pow 3 t).const_mul 4).const_add 1
      have h2 : HasDerivAt (fun s => 3 * s ^ 6) (3 * (6 * t ^ 5)) t := by
        simpa using (hasDerivAt_pow 6 t).const_mul 3
      exact (h1.add h2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s => 1 + 3 * s ^ 4) (12 * t ^ 3) t := by
      have h1 : HasDerivAt (fun s => 1 + 3 * s ^ 4) (3 * (4 * t ^ 3)) t := by
        simpa using ((hasDerivAt_pow 4 t).const_mul 3).const_add 1
      exact h1.congr_deriv (by ring)
    have hlog1 := (hd1.log (hden1_pos t ht).ne').const_mul (1 / 3 : ℝ)
    have hlog2 := (hd2.log (hden2_pos t ht).ne').const_mul (1 / 2 : ℝ)
    refine (hlog1.sub hlog2).congr_deriv ?_
    dsimp only [g]
    have hd1_ne : 1 + 4 * t ^ 3 + 3 * t ^ 6 ≠ 0 := (hden1_pos t ht).ne'
    have hd2_ne : 1 + 3 * t ^ 4 ≠ 0 := (hden2_pos t ht).ne'
    have hprod_ne : (1 + 4 * t ^ 3 + 3 * t ^ 6) * (1 + 3 * t ^ 4) ≠ 0 := mul_ne_zero hd1_ne hd2_ne
    rw [eq_div_iff hprod_ne]
    have hA : (1 / 3 : ℝ) * ((12 * t ^ 2 + 18 * t ^ 5) / (1 + 4 * t ^ 3 + 3 * t ^ 6)) *
        ((1 + 4 * t ^ 3 + 3 * t ^ 6) * (1 + 3 * t ^ 4)) =
        (4 * t ^ 2 + 6 * t ^ 5) * (1 + 3 * t ^ 4) := by
      rw [mul_assoc, ← mul_assoc _ (1 + 4 * t ^ 3 + 3 * t ^ 6), div_mul_cancel₀ _ hd1_ne]; ring
    have hB : (1 / 2 : ℝ) * (12 * t ^ 3 / (1 + 3 * t ^ 4)) *
        ((1 + 4 * t ^ 3 + 3 * t ^ 6) * (1 + 3 * t ^ 4)) =
        6 * t ^ 3 * (1 + 4 * t ^ 3 + 3 * t ^ 6) := by
      rw [mul_comm (1 + 4 * t ^ 3 + 3 * t ^ 6), mul_assoc, ← mul_assoc _ (1 + 3 * t ^ 4),
          div_mul_cancel₀ _ hd2_ne]; ring
    rw [sub_mul, hA, hB]; ring
  -- `g'(t) = -6 + 18 t^2 - 48 t^3 < 0` on `[0, 1]`!
  -- Elementary algebraic identity: `6 - 18 t^2 + 48 t^3 = 45/8 + 3/8 * (4 t - 1)^2 * (8 t + 1) > 0` for `t ≥ 0`!!
  have hg_anti : StrictAntiOn g (Set.Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · exact (((continuous_const.sub (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_pow 3))).sub (continuous_const.mul (continuous_pow 4))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      have hg_d : HasDerivAt g (-6 + 18 * t ^ 2 - 48 * t ^ 3) t := by
        have h1 : HasDerivAt (fun s => 4 - 6 * s) (0 - 6 * 1) t :=
          (hasDerivAt_const t (4 : ℝ)).sub ((hasDerivAt_id t).const_mul 6)
        have h2 : HasDerivAt (fun s => 6 * s ^ 3) (6 * (3 * t ^ 2)) t := by
          simpa using (hasDerivAt_pow 3 t).const_mul 6
        have h3 : HasDerivAt (fun s => 12 * s ^ 4) (12 * (4 * t ^ 3)) t := by
          simpa using (hasDerivAt_pow 4 t).const_mul 12
        convert (h1.add h2).sub h3 using 1; ring
      rw [hg_d.deriv]
      have hident : -6 + 18 * t ^ 2 - 48 * t ^ 3 = -(45 / 8) - (3 / 8) * (4 * t - 1) ^ 2 * (8 * t + 1) := by ring
      rw [hident]
      have hnn : 0 ≤ (3 / 8 : ℝ) * (4 * t - 1) ^ 2 * (8 * t + 1) := by
        have : 0 < t := ht.1; positivity
      linarith
  -- `g(0) = 4 > 0` and `g(1) = -8 < 0`, so `g` has a unique root `x₀ ∈ (0, 1)`
  have hg_cont : Continuous g :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 3))).sub (continuous_const.mul (continuous_pow 4))
  have hg0 : g 0 = 4 := by dsimp only [g]; norm_num
  have hg1 : g 1 = -8 := by dsimp only [g]; norm_num
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1)
    hg_cont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (g 1) (g 0) by rw [hg0, hg1]; constructor <;> norm_num)
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; simp
  have hφ1 : φ 1 = 0 := by
    dsimp only [φ]
    have h8 : (1 + 4 * (1 : ℝ) ^ 3 + 3 * (1 : ℝ) ^ 6) = 2 ^ 3 := by norm_num
    have h4 : (1 + 3 * (1 : ℝ) ^ 4) = 2 ^ 2 := by norm_num
    rw [h8, h4, Real.log_pow, Real.log_pow]; push_cast; ring
  -- `φ` is strictly increasing on `[0, x₀]` and strictly decreasing on `[x₀, 1]`!
  have hφ_inc : StrictMonoOn φ (Set.Icc 0 x₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 x₀)
    · exact fun t ht => (hφ_deriv t ⟨ht.1, ht.2.trans hx₀_mem.2.le⟩).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hφ_deriv t ⟨ht.1.le, ht.2.le.trans hx₀_mem.2.le⟩).deriv]
      have hgt : 0 < g t := by
        rw [← hx₀_zero]
        exact hg_anti ⟨ht.1.le, ht.2.le.trans hx₀_mem.2.le⟩ ⟨hx₀_mem.1.le, hx₀_mem.2.le⟩ ht.2
      exact div_pos (mul_pos (sq_pos_of_pos ht.1) hgt)
        (mul_pos (hden1_pos t ⟨ht.1.le, ht.2.le.trans hx₀_mem.2.le⟩) (hden2_pos t ⟨ht.1.le, ht.2.le.trans hx₀_mem.2.le⟩))
  have hφ_dec : StrictAntiOn φ (Set.Icc x₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x₀ 1)
    · exact fun t ht => (hφ_deriv t ⟨hx₀_mem.1.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hφ_deriv t ⟨hx₀_mem.1.le.trans ht.1.le, ht.2.le⟩).deriv]
      have hlt : g t < 0 := by
        rw [← hx₀_zero]
        exact hg_anti ⟨hx₀_mem.1.le, hx₀_mem.2.le⟩ ⟨hx₀_mem.1.le.trans ht.1.le, ht.2.le⟩ ht.1
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos (hx₀_mem.1.trans ht.1)) hlt)
        (mul_pos (hden1_pos t ⟨hx₀_mem.1.le.trans ht.1.le, ht.2.le⟩) (hden2_pos t ⟨hx₀_mem.1.le.trans ht.1.le, ht.2.le⟩))
  by_cases hle : x ≤ x₀
  · rw [← hφ0]
    exact hφ_inc ⟨le_rfl, hx₀_mem.1.le⟩ ⟨hx0.le, hle⟩ hx0
  · push Not at hle
    rw [← hφ1]
    exact hφ_dec ⟨hle.le, hx1.le⟩ ⟨hx₀_mem.2.le, le_rfl⟩ hx1

set_option maxHeartbeats 600000 in
/-- Helper: `projEntropy` of a 1-dimensional line `span {u}` for `U = ⊤ ≤ Fin 1 → 𝔽` (`|𝔽| = 2`)
equals `qEntropy 2 (∑ v, if (pairingEV u v).1 0 = 1 then Q v else 0)`. -/
private lemma projEntropy_line_binary {r : ℕ} (hq2 : Fintype.card 𝔽 = 2)
    {Q : QuotD (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (r + 1) → ℝ} (hQ : IsProbDist Q)
    (u : zeroSumHyperplane 𝔽 (r + 1)) (hu : u ≠ 0) :
    projEntropy Q (Submodule.span 𝔽 {u}) =
      qEntropy 2 (∑ v : QuotD (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (r + 1),
        if (pairingEV u v).1 0 = 1 then Q v else 0) := by
  let U : Submodule 𝔽 (Fin 1 → 𝔽) := ⊤
  let V : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)) := Submodule.span 𝔽 {u}
  let uV : V := ⟨u, Submodule.subset_span (Set.mem_singleton u)⟩
  have huV_ne : uV ≠ 0 := fun h => hu (congr_arg Subtype.val h)
  -- Every `w : V` is `0` or `uV` (since `|𝔽| = 2`)
  have hV_cases : ∀ w : V, w = 0 ∨ w = uV := by
    intro w
    have hmem : w.1 ∈ Submodule.span 𝔽 ({u} : Set (zeroSumHyperplane 𝔽 (r + 1))) := w.2
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨α, hα⟩ := hmem
    rcases card2_zero_or_one hq2 α with rfl | rfl
    · left; apply Subtype.ext; simpa using hα.symm
    · right; apply Subtype.ext; simp only [one_smul] at hα; exact hα.symm
  let g : (Fin 1 → 𝔽) → (V → U) := fun y w => if w = 0 then 0 else ⟨y, Submodule.mem_top⟩
  have hg_inj : Function.Injective g := by
    intro y₁ y₂ h
    have h1 := congr_fun h uV
    simp only [g, if_neg huV_ne] at h1
    exact congr_arg Subtype.val h1
  have hproj_eq : ∀ v : QuotD U (r + 1), projMap V v = g ((pairingEV u v).1) := by
    intro v; funext w
    rcases hV_cases w with rfl | rfl
    · simp only [projMap, g, ↓reduceIte, ZeroMemClass.coe_zero]
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      change ∑ i : Fin (r + 1), (0 : 𝔽) • x i = 0
      simp
    · simp only [projMap, g, if_neg huV_ne, uV]
  let P_line := pushforward (fun v : QuotD U (r + 1) => (pairingEV u v).1) Q
  have hP_line : IsProbDist P_line := pushforward_isProbDist _ hQ
  have hpf_g : ∀ y : Fin 1 → 𝔽, pushforward (projMap V) Q (g y) = P_line y := by
    intro y; unfold pushforward P_line
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and, hproj_eq v]
    exact ⟨fun h => hg_inj h, fun h => congr_arg g h⟩
  have hent_eq : projEntropy Q V = discEntropy (Fintype.card 𝔽) P_line := by
    unfold projEntropy
    rw [discEntropy_eq_natEntropy_div, discEntropy_eq_natEntropy_div]
    apply congrArg (· / Real.log (Fintype.card 𝔽 : ℝ))
    unfold natEntropy
    apply congrArg Neg.neg
    have hne01 : (0 : Fin 1 → 𝔽) ≠ (fun _ => 1) := fun h => zero_ne_one (congr_fun h 0)
    have hsum_V : ∑ f : V → U, pushforward (projMap V) Q f * Real.log (pushforward (projMap V) Q f) =
        pushforward (projMap V) Q (g 0) * Real.log (pushforward (projMap V) Q (g 0)) +
        pushforward (projMap V) Q (g (fun _ => 1)) * Real.log (pushforward (projMap V) Q (g (fun _ => 1))) := by
      rw [← Finset.sum_subset (s₁ := {g 0, g (fun _ => 1)}) (Finset.subset_univ _),
          Finset.sum_pair (hg_inj.ne hne01)]
      intro f _ hf
      simp only [mem_insert, mem_singleton, not_or] at hf
      have hpf0 : pushforward (projMap V) Q f = 0 := by
        unfold pushforward; apply Finset.sum_eq_zero; intro v hv
        exfalso
        have hfv : g ((pairingEV u v).1) = f := (hproj_eq v).symm.trans (mem_filter.mp hv).2
        rcases card2_zero_or_one hq2 ((pairingEV u v).1 0) with h0 | h1
        · have hy : (pairingEV u v).1 = 0 := funext fun i => by fin_cases i; exact h0
          rw [hy] at hfv; exact hf.1 hfv.symm
        · have hy : (pairingEV u v).1 = (fun _ => 1) := funext fun i => by fin_cases i; exact h1
          rw [hy] at hfv; exact hf.2 hfv.symm
      rw [hpf0, zero_mul]
    have hsum_L : ∑ y : Fin 1 → 𝔽, P_line y * Real.log (P_line y) =
        P_line 0 * Real.log (P_line 0) + P_line (fun _ => 1) * Real.log (P_line (fun _ => 1)) := by
      rw [← Finset.sum_subset (s₁ := {0, fun _ => 1}) (Finset.subset_univ _), Finset.sum_pair hne01]
      intro y _ hy
      simp only [mem_insert, mem_singleton, not_or] at hy
      exfalso
      rcases card2_zero_or_one hq2 (y 0) with h0 | h1
      · exact hy.1 (funext fun i => by fin_cases i; exact h0)
      · exact hy.2 (funext fun i => by fin_cases i; exact h1)
    rw [hsum_V, hsum_L, hpf_g 0, hpf_g (fun _ => 1)]
  rw [hent_eq]
  have hP1 : P_line (fun _ => 1) = ∑ v : QuotD U (r + 1), if (pairingEV u v).1 0 = 1 then Q v else 0 := by
    unfold P_line pushforward; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro v _
    have hiff : (pairingEV u v).1 = (fun _ => 1) ↔ (pairingEV u v).1 0 = 1 :=
      ⟨fun h => congr_fun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
    simp [hiff]
  have hP0 : P_line 0 = 1 - ∑ v : QuotD U (r + 1), if (pairingEV u v).1 0 = 1 then Q v else 0 := by
    have hsum2 : P_line 0 + P_line (fun _ => 1) = 1 := by
      have huniv : (univ : Finset (Fin 1 → 𝔽)) = {0, fun _ => 1} := by
        ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        rcases card2_zero_or_one hq2 (x 0) with h0 | h1
        · left; funext i; fin_cases i; exact h0
        · right; funext i; fin_cases i; exact h1
      have hne : (0 : Fin 1 → 𝔽) ≠ (fun _ => 1) := fun h => zero_ne_one (congr_fun h 0)
      have := hP_line.2; rw [huniv, Finset.sum_pair hne] at this; exact this
    linarith
  exact discEntropy_bern_eq_qEntropy2 hq2 hP_line hP1 hP0

/-- **Proposition 4 (Part 1, `prop:small-L`)**: Scalar Binary `L = 2` (`t = 3`, `r = 2`, `p ∈ (0, 1/4)`). -/
theorem prop_small_L2 (hq2 : Fintype.card 𝔽 = 2) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 4) :
    let U : Submodule 𝔽 (Fin 1 → 𝔽) := ⊤
    let z₃ : ℝ := p / (1 - 3 * p)
    (∀ z : ℝ, P_poly U 3 z = 1 + 3 * z) ∧
    z₃ ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∑ v : QuotD U 3, minorityTilt U 3 z₃ v * (minorityCost v : ℝ)) = 3 * p ∧
    saddleEntropy U 3 p = qEntropy 2 (3 * p) + 3 * p * logq 2 3 ∧
    saddleEntropy U 3 p = logq 2 (P_poly U 3 z₃) - 3 * p * logq 2 z₃ ∧
    discEntropy 2 (minorityTilt U 3 z₃) = saddleEntropy U 3 p ∧
    0 < saddleEntropy U 3 p ∧ saddleEntropy U 3 p < 2 ∧
    (∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 3), V ≠ ⊥ → V ≠ ⊤ →
      ((Module.finrank 𝔽 V : ℝ) / 2) * saddleEntropy U 3 p <
        projEntropy (minorityTilt U 3 z₃) V) ∧
    (∀ (m : ℕ) (C : Submodule 𝔽 (Fin m → U)), ¬ HasSmallerRankList (L := 2) U p C) := by
  intro U z₃
  have h1m3p : 0 < 1 - 3 * p := by linarith
  have hz₃_pos : 0 < z₃ := div_pos hp0 h1m3p
  have hz₃_lt1 : z₃ < 1 := by dsimp only [z₃]; rw [div_lt_one h1m3p]; linarith
  have hP3 : ∀ z : ℝ, P_poly U 3 z = 1 + 3 * z := P_poly_binary_3 hq2
  have hPz₃ : P_poly U 3 z₃ = 1 / (1 - 3 * p) := by
    rw [hP3]; dsimp only [z₃]; field_simp [h1m3p.ne']; ring
  -- Mean cost at `z₃` is `3 * z₃ / (1 + 3 * z₃) = 3 * p`
  have hmean : (∑ v : QuotD U 3, minorityTilt U 3 z₃ v * (minorityCost v : ℝ)) = 3 * p := by
    -- Notice `∑ v, z^w(v) * w(v) = 3 * z` (by differentiating `1 + 3 z` or direct 4-element sum)
    have hd : HasDerivAt (fun s => P_poly U 3 s) (∑ v : QuotD U 3, (minorityCost v : ℝ) * z₃ ^ (minorityCost v - 1)) z₃ := by
      unfold P_poly; apply HasDerivAt.fun_sum; intro v _; exact hasDerivAt_pow (minorityCost v) z₃
    have hd2 : HasDerivAt (fun s => P_poly U 3 s) 3 z₃ := by
      have hfn : (fun s => P_poly U 3 s) = fun s => 1 + 3 * s := funext hP3
      rw [hfn]; simpa using ((hasDerivAt_id z₃).const_mul 3).const_add 1
    have hsum_deriv : (∑ v : QuotD U 3, (minorityCost v : ℝ) * z₃ ^ (minorityCost v - 1)) = 3 := hd.unique hd2
    have hnum : (∑ v : QuotD U 3, z₃ ^ minorityCost v * (minorityCost v : ℝ)) = 3 * z₃ := by
      have h1 : ∀ v : QuotD U 3, z₃ ^ minorityCost v * (minorityCost v : ℝ) =
          z₃ * ((minorityCost v : ℝ) * z₃ ^ (minorityCost v - 1)) := by
        intro v; cases hw : minorityCost v with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
      simp_rw [h1, ← Finset.mul_sum, hsum_deriv]; ring
    unfold minorityTilt
    have hrew : ∀ v : QuotD U 3, z₃ ^ minorityCost v / P_poly U 3 z₃ * (minorityCost v : ℝ) =
        (z₃ ^ minorityCost v * (minorityCost v : ℝ)) / P_poly U 3 z₃ := fun _ => by ring
    simp_rw [hrew, ← Finset.sum_div, hnum, hPz₃]
    dsimp only [z₃]; field_simp [h1m3p.ne']
  -- Saddle identity `saddleEntropy U 3 p = log₂(1 + 3 z₃) - 3 p log₂ z₃ = h₂(3p) + 3p log₂ 3`
  have hobj_z₃ : logq 2 (P_poly U 3 z₃) - 3 * p * logq 2 z₃ = qEntropy 2 (3 * p) + 3 * p * logq 2 3 := by
    rw [hPz₃]
    unfold qEntropy logq
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h1 : Real.log (1 / (1 - 3 * p)) = -Real.log (1 - 3 * p) := by
      rw [Real.log_div one_ne_zero h1m3p.ne', Real.log_one, zero_sub]
    have h2 : Real.log z₃ = Real.log p - Real.log (1 - 3 * p) := by
      dsimp only [z₃]; exact Real.log_div hp0.ne' h1m3p.ne'
    have h3 : Real.log (3 * p) = Real.log 3 + Real.log p := Real.log_mul (by norm_num) hp0.ne'
    have h2m1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [h1, h2, h3, h2m1, Real.log_one, zero_div, mul_zero]
    have hlog2' : Real.log ((2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2']; ring
  have hH_eq : saddleEntropy U 3 p = logq 2 (P_poly U 3 z₃) - 3 * p * logq 2 z₃ := by
    unfold saddleEntropy
    rw [hq2]
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    -- Show `log₂(1 + 3 z) - 3 p log₂ z` is minimized at `z = z₃` via `log(1 + 3 z) - 3 p log z ≥ log(1 + 3 z₃) - 3 p log z₃`
    have hmin : ∀ z : ℝ, 0 < z →
        logq 2 (P_poly U 3 z₃) - 3 * p * logq 2 z₃ ≤
        logq 2 (P_poly U 3 z) - ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * p * logq 2 z := by
      intro z hz
      have hcast : ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * p = 3 * p := by norm_num
      rw [hcast]
      -- By `natKL_nonneg` between `Q_{z₃}` and `Q_z`!
      have hKL := natKL_nonneg (minorityTilt_isProbDist U 3 hz₃_pos) (minorityTilt_isProbDist U 3 hz)
        (fun v _ => div_pos (pow_pos hz _) (P_poly_pos U 3 hz))
      have hKL_eq : natKL (minorityTilt U 3 z₃) (minorityTilt U 3 z) =
          Real.log 2 * ((logq 2 (P_poly U 3 z) - 3 * p * logq 2 z) -
                        (logq 2 (P_poly U 3 z₃) - 3 * p * logq 2 z₃)) := by
        unfold natKL
        have hterm : ∀ v : QuotD U 3,
            minorityTilt U 3 z₃ v * Real.log (minorityTilt U 3 z₃ v / minorityTilt U 3 z v) =
            minorityTilt U 3 z₃ v * (minorityCost v : ℝ) * (Real.log z₃ - Real.log z) +
            minorityTilt U 3 z₃ v * (Real.log (P_poly U 3 z) - Real.log (P_poly U 3 z₃)) := by
          intro v
          have hp1 := P_poly_pos U 3 hz₃_pos
          have hp2 := P_poly_pos U 3 hz
          have hdiv : minorityTilt U 3 z₃ v / minorityTilt U 3 z v =
              (z₃ ^ minorityCost v / z ^ minorityCost v) * (P_poly U 3 z / P_poly U 3 z₃) := by
            unfold minorityTilt; field_simp [hp1.ne', hp2.ne', (pow_pos hz _).ne']
          rw [hdiv, Real.log_mul (div_pos (pow_pos hz₃_pos _) (pow_pos hz _)).ne' (div_pos hp2 hp1).ne',
              Real.log_div (pow_pos hz₃_pos _).ne' (pow_pos hz _).ne',
              Real.log_div hp2.ne' hp1.ne', Real.log_pow, Real.log_pow]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hmean, (minorityTilt_isProbDist U 3 hz₃_pos).2]
        unfold logq; field_simp [hlog2_pos.ne']; ring
      rw [hKL_eq] at hKL
      nlinarith
    apply le_antisymm
    · apply csInf_le
      · refine ⟨logq 2 (P_poly U 3 z₃) - 3 * p * logq 2 z₃, ?_⟩
        rintro _ ⟨z, hz, rfl⟩; exact hmin z hz.1
      · refine ⟨z₃, ⟨hz₃_pos, hz₃_lt1.le⟩, ?_⟩; norm_num
    · apply le_csInf
      · exact ⟨_, ⟨z₃, ⟨hz₃_pos, hz₃_lt1.le⟩, rfl⟩⟩
      · rintro _ ⟨z, hz, rfl⟩; exact hmin z hz.1
  have hH_ent : discEntropy 2 (minorityTilt U 3 z₃) = saddleEntropy U 3 p := by
    rw [hH_eq, discEntropy_eq_natEntropy_div]
    unfold natEntropy logq
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hPpos := P_poly_pos U 3 hz₃_pos
    have hterm : ∀ v : QuotD U 3,
        minorityTilt U 3 z₃ v * Real.log (minorityTilt U 3 z₃ v) =
        minorityTilt U 3 z₃ v * (minorityCost v : ℝ) * Real.log z₃ -
        minorityTilt U 3 z₃ v * Real.log (P_poly U 3 z₃) := by
      intro v; unfold minorityTilt
      rw [Real.log_div (pow_pos hz₃_pos _).ne' hPpos.ne', Real.log_pow]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, (minorityTilt_isProbDist U 3 hz₃_pos).2]
    field_simp [hlog2_pos.ne']; ring
  -- `0 < H < 2`
  have hH_pos : 0 < saddleEntropy U 3 p := by
    rw [← hH_ent, discEntropy_eq_natEntropy_div]
    apply div_pos _ (Real.log_pos (by norm_num))
    unfold natEntropy
    -- Every term `-Q(v) log Q(v) > 0` since `0 < Q(v) < 1`!
    have hQpos : ∀ v : QuotD U 3, 0 < minorityTilt U 3 z₃ v := fun _ => div_pos (pow_pos hz₃_pos _) (P_poly_pos U 3 hz₃_pos)
    have hQlt1 : ∀ v : QuotD U 3, minorityTilt U 3 z₃ v < 1 := by
      intro v; unfold minorityTilt
      rw [div_lt_one (P_poly_pos U 3 hz₃_pos), hP3]
      have hle1 : z₃ ^ minorityCost v ≤ 1 := pow_le_one₀ hz₃_pos.le hz₃_lt1.le
      linarith
    have hneg : ∑ v : QuotD U 3, minorityTilt U 3 z₃ v * Real.log (minorityTilt U 3 z₃ v) < 0 := by
      apply Finset.sum_neg (fun v _ => mul_neg_of_pos_of_neg (hQpos v) (Real.log_neg (hQpos v) (hQlt1 v)))
        ⟨0, mem_univ 0⟩
    linarith
  have hH_lt2 : saddleEntropy U 3 p < 2 := by
    rw [← hH_ent, discEntropy_eq_natEntropy_div]
    have hlog2_pos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hlog2_pos]
    have hcard4 : Fintype.card (QuotD U 3) = 4 := by
      rw [Fintype.card_congr (quotDEquiv U 2).toEquiv]; simp [U, Fintype.card_pi, hq2]
    have hne_unif : minorityTilt U 3 z₃ ≠ fun _ => 1 / (Fintype.card (QuotD U 3) : ℝ) := by
      intro heq
      have h0 := congr_fun heq 0
      rw [hcard4] at h0
      have hw0 : minorityCost (0 : QuotD U 3) = 0 := by
        change tupleMinorityCost (fun _ => (0 : Fin 1 → 𝔽)) = 0
        unfold tupleMinorityCost
        exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ (mem_univ 0)).trans (by simp [hammingDist_self]))
      unfold minorityTilt at h0; rw [hw0, pow_zero, hPz₃] at h0
      have : 1 - 3 * p = 1 / 4 := by field_simp [h1m3p.ne'] at h0; norm_cast at h0; linarith
      linarith
    have hlt := natEntropy_lt_log_card_of_ne_uniform (minorityTilt_isProbDist U 3 hz₃_pos) hne_unif
    rw [hcard4] at hlt
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log ((2 : ℕ) : ℝ) := by
      rw [show (4 : ℝ) = ((2 : ℕ) : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    simpa [hlog4] using hlt
  -- Strict projection gap via `proj_gap_of_line_gap`!
  have hproj_gap : ∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 3), V ≠ ⊥ → V ≠ ⊤ →
      ((Module.finrank 𝔽 V : ℝ) / 2) * saddleEntropy U 3 p < projEntropy (minorityTilt U 3 z₃) V := by
    have hline : ∀ u : zeroSumHyperplane 𝔽 3, u ≠ 0 →
        discEntropy (Fintype.card 𝔽) (minorityTilt U 3 z₃) / (2 : ℝ) <
          projEntropy (minorityTilt U 3 z₃) (Submodule.span 𝔽 {u}) := by
      intro u hu
      rw [projEntropy_line_binary hq2 (minorityTilt_isProbDist U 3 hz₃_pos) u hu, hq2, hH_ent]
      -- Compute `q_u = ∑ v, if (pairingEV u v).1 0 = 1 then Q(v) else 0 = 2 * p`!
      have hqu : (∑ v : QuotD U 3, if (pairingEV u v).1 0 = 1 then minorityTilt U 3 z₃ v else 0) = 2 * p := by
        -- Since `u ∈ E \ {0}` in `𝔽₂^3`, `u` has exactly two `1`s and one `0`; hence
        -- among the 4 elements of `QuotD U 3`, `pairingEV u v = 1` on exactly TWO of the 3 cost-1 elements!
        have hsum_u : u.1 0 + u.1 1 + u.1 2 = 0 := by
          have hmem : ∑ i : Fin 3, u.1 i = 0 := u.2
          rw [Fin.sum_univ_three] at hmem; exact hmem
        have hnz_u : u.1 0 ≠ 0 ∨ u.1 1 ≠ 0 ∨ u.1 2 ≠ 0 := by
          by_contra h0; push Not at h0
          apply hu; apply Subtype.ext; funext i; fin_cases i <;> tauto
        rw [← Equiv.sum_comp (quotDEquiv U 2).symm.toEquiv]
        let eU : Bool ≃ U :=
          { toFun := fun b => ⟨fun _ => if b then 1 else 0, Submodule.mem_top⟩
            invFun := fun u => decide (u.1 0 = 1)
            left_inv := fun b => by cases b <;> simp
            right_inv := fun u => by
              apply Subtype.ext; funext j; fin_cases j
              rcases card2_zero_or_one hq2 (u.1 0) with h | h <;> simp [h] }
        let e2 : Bool × Bool ≃ (Fin 2 → U) :=
          { toFun := fun ab i => match i with | ⟨0, _⟩ => eU ab.1 | ⟨1, _⟩ => eU ab.2
            invFun := fun f => (eU.symm (f 0), eU.symm (f 1))
            left_inv := fun ⟨a, b⟩ => by simp
            right_inv := fun f => by funext i; fin_cases i <;> simp }
        rw [← Equiv.sum_comp e2]
        have h1p1 := card2_one_add_one hq2
        have hpair_val : ∀ ab : Bool × Bool,
            (pairingEV u ((quotDEquiv U 2).symm (e2 ab))).1 0 =
              u.1 0 * (if ab.1 then 1 else 0) + u.1 1 * (if ab.2 then 1 else 0) := by
          intro ab
          rw [quotDEquiv_symm_eq]
          change (∑ i : Fin 3, u.1 i • (Fin.snoc (α := fun _ => U) (e2 ab) 0 i)).1 0 = _
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Fin.sum_univ_three, Fin.snoc, ZeroMemClass.coe_zero, Pi.zero_apply,
            mul_zero, add_zero, e2, eU, Equiv.coe_fn_mk]
          simp
        have hcost_ab : ∀ ab : Bool × Bool,
            minorityCost ((quotDEquiv U 2).symm (e2 ab)) = if ab.1 = false ∧ ab.2 = false then 0 else 1 := by
          intro ab
          let w := e2 ab
          let x : Fin 3 → U := Fin.snoc (α := fun _ => U) w 0
          rw [quotDEquiv_symm_eq]
          change tupleMinorityCost (fun i : Fin 3 => (x i).1) = _
          rw [tupleMinorityCost_eq_sum_coord, Fin.sum_univ_one]
          have hcnt0 : (univ.filter fun i : Fin 3 => (x i).1 0 = 0).card =
              (if ab.1 then 0 else 1) + (if ab.2 then 0 else 1) + 1 := by
            rw [Finset.card_filter, Fin.sum_univ_three]
            rcases ab with ⟨a, b⟩; cases a <;> cases b <;> simp [x, w, e2, eU, Fin.snoc, zero_ne_one, one_ne_zero]
          have hcnt1 : (univ.filter fun i : Fin 3 => (x i).1 0 = 1).card =
              (if ab.1 then 1 else 0) + (if ab.2 then 1 else 0) := by
            rw [Finset.card_filter, Fin.sum_univ_three]
            rcases ab with ⟨a, b⟩; cases a <;> cases b <;> simp [x, w, e2, eU, Fin.snoc, zero_ne_one, one_ne_zero]
          have hsup : univ.sup' univ_nonempty (fun α : 𝔽 => (univ.filter fun i : Fin 3 => (x i).1 0 = α).card) =
              max (univ.filter fun i : Fin 3 => (x i).1 0 = 0).card
                  (univ.filter fun i : Fin 3 => (x i).1 0 = 1).card := by
            apply le_antisymm
            · rw [Finset.sup'_le_iff]; intro α _
              rcases card2_zero_or_one hq2 α with rfl | rfl
              · exact le_max_left _ _
              · exact le_max_right _ _
            · exact max_le
                (Finset.le_sup' (fun α : 𝔽 => (univ.filter fun i : Fin 3 => (x i).1 0 = α).card) (mem_univ 0))
                (Finset.le_sup' (fun α : 𝔽 => (univ.filter fun i : Fin 3 => (x i).1 0 = α).card) (mem_univ 1))
          rw [hsup, hcnt0, hcnt1]
          cases ab.1 <;> cases ab.2 <;> simp
        simp only [LinearEquiv.coe_toEquiv, Equiv.coe_fn_mk, hpair_val, minorityTilt, hcost_ab, hPz₃]
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        have hzP : z₃ / (1 / (1 - 3 * p)) = p := by
          dsimp only [z₃]; rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h1m3p.ne']
        rcases card2_zero_or_one hq2 (u.1 0) with h0 | h0 <;>
        rcases card2_zero_or_one hq2 (u.1 1) with h1 | h1 <;>
        rcases card2_zero_or_one hq2 (u.1 2) with h2 | h2
        · exfalso; simp [h0, h1, h2] at hnz_u
        · exfalso; simp [h0, h1, h2] at hsum_u
        · exfalso; simp [h0, h1, h2] at hsum_u
        · simp only [h0, h1, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, and_self, mul_zero, zero_mul, one_mul, zero_add, add_zero, zero_ne_one, one_ne_zero, ↓reduceIte, pow_zero, pow_one, hzP]; ring
        · exfalso; simp [h0, h1, h2] at hsum_u
        · simp only [h0, h1, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, and_self, mul_zero, zero_mul, one_mul, zero_add, add_zero, zero_ne_one, one_ne_zero, ↓reduceIte, pow_zero, pow_one, hzP]; ring
        · simp only [h0, h1, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, and_self, mul_zero, zero_mul, one_mul, zero_add, add_zero, h1p1, zero_ne_one, one_ne_zero, ↓reduceIte, pow_zero, pow_one, hzP]; ring
        · exfalso; rw [h0, h1, h2, h1p1, zero_add] at hsum_u; exact one_ne_zero hsum_u
      rw [hqu]
      -- Show `H / 2 < qEntropy 2 (2 * p)` via `natKL_pos_of_ne` between `P_Q = (1-3p, p, p, p)` and `Bern(2p)^2`!
      let P_Q : Bool × Bool → ℝ := fun ab => if ab.1 = false ∧ ab.2 = false then 1 - 3 * p else p
      let P_B : Bool × Bool → ℝ := fun ab => (if ab.1 then 2 * p else 1 - 2 * p) * (if ab.2 then 2 * p else 1 - 2 * p)
      have hPQ : IsProbDist P_Q := ⟨fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [P_Q] <;> linarith,
        by rw [Fintype.sum_prod_type]; simp [P_Q]; ring⟩
      have hPB : IsProbDist P_B := ⟨fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [P_B] <;> nlinarith,
        by rw [Fintype.sum_prod_type]; simp [P_B]; ring⟩
      have hPB_pos : ∀ ab : Bool × Bool, 0 < P_B ab := fun ⟨a, b⟩ => by
        cases a <;> cases b <;> simp [P_B] <;> nlinarith
      have hne_QB : P_Q ≠ P_B := by
        intro h; have h11 := congr_fun h (true, true); simp [P_Q, P_B] at h11; nlinarith
      have hKL_pos := natKL_pos_of_ne hPQ hPB hPB_pos hne_QB
      have hKL_eq : natKL P_Q P_B = Real.log ((2 : ℕ) : ℝ) * (2 * qEntropy 2 (2 * p) - saddleEntropy U 3 p) := by
        rw [hH_eq, hobj_z₃]
        unfold natKL qEntropy logq
        rw [Fintype.sum_prod_type]
        have h2m1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
        simp only [Fintype.sum_bool, P_Q, P_B, Bool.true_eq_false, Bool.false_eq_true, false_and, true_and, and_self, ↓reduceIte,
          h2m1, Real.log_one, zero_div, mul_zero]
        have hlog2 : Real.log ((2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
        have h2p_pos : 0 < 2 * p := by linarith
        have h1m2p_pos : 0 < 1 - 2 * p := by linarith
        have h3p_pos : 0 < 3 * p := by linarith
        rw [Real.log_div hp0.ne' (mul_pos h2p_pos h2p_pos).ne', Real.log_mul h2p_pos.ne' h2p_pos.ne',
            Real.log_div hp0.ne' (mul_pos h2p_pos h1m2p_pos).ne', Real.log_mul h2p_pos.ne' h1m2p_pos.ne',
            Real.log_div hp0.ne' (mul_pos h1m2p_pos h2p_pos).ne', Real.log_mul h1m2p_pos.ne' h2p_pos.ne',
            Real.log_div h1m3p.ne' (mul_pos h1m2p_pos h1m2p_pos).ne', Real.log_mul h1m2p_pos.ne' h1m2p_pos.ne',
            Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hp0.ne']
        field_simp [hlog2]; ring
      rw [hKL_eq] at hKL_pos
      have hlog2_pos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
      nlinarith
    intro V hV0 hVtop
    have h := proj_gap_of_line_gap (r := 2) le_rfl (minorityTilt_isProbDist U 3 hz₃_pos)
      (minorityTilt_permAutD U z₃) hline V hV0 hVtop
    rwa [hq2, hH_ent] at h
  -- No smaller rank for `L = 2`: 3 distinct vectors in `Fin m → U` cannot lie in a 1-dim affine line over `𝔽₂`!
  have hno_sr : ∀ (m : ℕ) (C : Submodule 𝔽 (Fin m → U)), ¬ HasSmallerRankList (L := 2) U p C := by
    intro m C ⟨y, c, hc_inj, _, _, hrank_lt⟩
    let W := Submodule.span 𝔽 (Set.range fun i : Fin 2 => c i.castSucc - c (Fin.last 2))
    have hcard_le : 3 ≤ Fintype.card W := by
      have hmem : ∀ i : Fin 3, c i - c (Fin.last 2) ∈ W := by
        intro i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact Submodule.subset_span ⟨j, rfl⟩
        · rw [sub_self]; exact W.zero_mem
      have h1 := Fintype.card_le_of_injective (fun i : Fin 3 => (⟨c i - c (Fin.last 2), hmem i⟩ : W))
        (fun i₁ i₂ heq => hc_inj (sub_left_injective (congr_arg Subtype.val heq)))
      simpa using h1
    rw [Module.card_eq_pow_finrank (K := 𝔽) (V := W), hq2] at hcard_le
    have hle1 : Module.finrank 𝔽 W ≤ 1 := Nat.lt_succ_iff.mp hrank_lt
    have hpow : 2 ^ Module.finrank 𝔽 W ≤ 2 := by
      calc 2 ^ Module.finrank 𝔽 W ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle1
        _ = 2 := by norm_num
    omega
  exact ⟨hP3, ⟨hz₃_pos, hz₃_lt1⟩, hmean, hH_eq.trans hobj_z₃, hH_eq, hH_ent, hH_pos, hH_lt2, hproj_gap, hno_sr⟩

set_option maxHeartbeats 3200000 in
/-- **Proposition 4 (Part 2, `prop:small-L`)**: Scalar Binary `L = 3` (`t = 4`, `r = 3`, `p ∈ (0, 5/16)`).
Establishes `P(z) = 1 + 4 z + 3 z^2`, unique saddle `z₄ ∈ (0, 1)`, `H ∈ (0, 3)`, strict projection
gap for all proper nonzero `V < E`, strict affine-plane inequality `h₂(2p) + 2p log₂ 3 < (2/3) H`,
and exponential decay of smaller-rank lists uniformly for `0 ≤ k ≤ K + C log₂ m`, with
a decay rate depending only on `p`. -/
theorem prop_small_L3 (hq2 : Fintype.card 𝔽 = 2) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 5 / 16) :
    let U : Submodule 𝔽 (Fin 1 → 𝔽) := ⊤
    (∀ z : ℝ, P_poly U 4 z = 1 + 4 * z + 3 * z ^ 2) ∧
    (∃! z₄ : ℝ, z₄ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∑ v : QuotD U 4, minorityTilt U 4 z₄ v * (minorityCost v : ℝ)) = 4 * p ∧
      saddleEntropy U 4 p = logq 2 (P_poly U 4 z₄) - 4 * p * logq 2 z₄ ∧
      discEntropy 2 (minorityTilt U 4 z₄) = saddleEntropy U 4 p ∧
      0 < saddleEntropy U 4 p ∧ saddleEntropy U 4 p < 3 ∧
      (∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 4), V ≠ ⊥ → V ≠ ⊤ →
        ((Module.finrank 𝔽 V : ℝ) / 3) * saddleEntropy U 4 p <
          projEntropy (minorityTilt U 4 z₄) V)) ∧
    qEntropy 2 (2 * p) + 2 * p * logq 2 3 < (2 / 3 : ℝ) * saddleEntropy U 4 p ∧
    (∃ c' : ℝ, 0 < c' ∧ ∀ C_win ≥ (0 : ℝ), ∃ C' : ℝ, 0 < C' ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), k ≤ m →
        (k : ℝ) ≤ thresholdDim U 3 p m + C_win * logq 2 (m : ℝ) →
        (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := 3) U p C).card : ℝ) /
          ((kSubspaces U m k).card : ℝ) ≤ C' * Real.exp (-c' * (m : ℝ))) := by
  intro U
  have hP4 : ∀ z : ℝ, P_poly U 4 z = 1 + 4 * z + 3 * z ^ 2 := P_poly_binary_4 hq2
  have hd : 0 < Module.finrank 𝔽 U := by
    have : Module.finrank 𝔽 U = 1 := by simp [U]
    omega
  -- Mean cost function `μ(z) = (4 z + 6 z^2) / (1 + 4 z + 3 z^2)`
  have hmean_formula : ∀ z : ℝ, 0 < z →
      (∑ v : QuotD U 4, minorityTilt U 4 z v * (minorityCost v : ℝ)) =
        (4 * z + 6 * z ^ 2) / (1 + 4 * z + 3 * z ^ 2) := by
    intro z hz
    have hd1 : HasDerivAt (fun s => P_poly U 4 s) (∑ v : QuotD U 4, (minorityCost v : ℝ) * z ^ (minorityCost v - 1)) z := by
      unfold P_poly; apply HasDerivAt.fun_sum; intro v _; exact hasDerivAt_pow (minorityCost v) z
    have hd2 : HasDerivAt (fun s => P_poly U 4 s) (4 + 6 * z) z := by
      have hfn : (fun s => P_poly U 4 s) = fun s => 1 + 4 * s + 3 * s ^ 2 := funext hP4
      rw [hfn]
      have h1 : HasDerivAt (fun s => 1 + 4 * s) (4 * 1) z := by
        simpa using ((hasDerivAt_id z).const_mul 4).const_add 1
      have h2 : HasDerivAt (fun s => 3 * s ^ 2) (3 * (2 * z ^ 1)) z := by
        simpa using (hasDerivAt_pow 2 z).const_mul 3
      convert h1.add h2 using 1; ring
    have hsum_d : (∑ v : QuotD U 4, (minorityCost v : ℝ) * z ^ (minorityCost v - 1)) = 4 + 6 * z := hd1.unique hd2
    have hnum : (∑ v : QuotD U 4, z ^ minorityCost v * (minorityCost v : ℝ)) = 4 * z + 6 * z ^ 2 := by
      have h1 : ∀ v : QuotD U 4, z ^ minorityCost v * (minorityCost v : ℝ) =
          z * ((minorityCost v : ℝ) * z ^ (minorityCost v - 1)) := by
        intro v; cases hw : minorityCost v with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
      simp_rw [h1, ← Finset.mul_sum, hsum_d]; ring
    unfold minorityTilt
    have hrew : ∀ v : QuotD U 4, z ^ minorityCost v / P_poly U 4 z * (minorityCost v : ℝ) =
        (z ^ minorityCost v * (minorityCost v : ℝ)) / P_poly U 4 z := fun _ => by ring
    simp_rw [hrew, ← Finset.sum_div, hnum, hP4 z]
  -- Existence of `z₄ ∈ (0, 1)` with `(4 z₄ + 6 z₄^2) / (1 + 4 z₄ + 3 z₄^2) = 4 p` via IVT!
  let f_mean : ℝ → ℝ := fun z => (4 * z + 6 * z ^ 2) / (1 + 4 * z + 3 * z ^ 2)
  have hf_cont : ContinuousOn f_mean (Set.Icc 0 1) := by
    apply ContinuousOn.div
    · exact ((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_pow 2))).continuousOn
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_pow 2))).continuousOn
    · intro z hz; have : 0 ≤ z := hz.1; exact (by positivity : 0 < 1 + 4 * z + 3 * z ^ 2).ne'
  have hf0 : f_mean 0 = 0 := by dsimp only [f_mean]; norm_num
  have hf1 : f_mean 1 = 5 / 4 := by dsimp only [f_mean]; norm_num
  obtain ⟨z₄, hz₄_mem, hz₄_eq⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hf_cont
    (show 4 * p ∈ Set.Ioo (f_mean 0) (f_mean 1) by rw [hf0, hf1]; constructor <;> linarith)
  have hz₄_pos : 0 < z₄ := hz₄_mem.1
  have hz₄_lt1 : z₄ < 1 := hz₄_mem.2
  have hmean_z₄ : (∑ v : QuotD U 4, minorityTilt U 4 z₄ v * (minorityCost v : ℝ)) = 4 * p := by
    rw [hmean_formula z₄ hz₄_pos]; exact hz₄_eq
  -- Saddle identity `H = log₂ P(z₄) - 4 p log₂ z₄ = H₂(Q_{z₄})` and `0 < H < 3`
  have hH_eq : saddleEntropy U 4 p = logq 2 (P_poly U 4 z₄) - 4 * p * logq 2 z₄ := by
    unfold saddleEntropy; rw [hq2]
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hmin : ∀ z : ℝ, 0 < z →
        logq 2 (P_poly U 4 z₄) - 4 * p * logq 2 z₄ ≤
        logq 2 (P_poly U 4 z) - ((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * p * logq 2 z := by
      intro z hz
      have hcast : ((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * p = 4 * p := by norm_num
      rw [hcast]
      have hKL := natKL_nonneg (minorityTilt_isProbDist U 4 hz₄_pos) (minorityTilt_isProbDist U 4 hz)
        (fun v _ => div_pos (pow_pos hz _) (P_poly_pos U 4 hz))
      have hKL_eq : natKL (minorityTilt U 4 z₄) (minorityTilt U 4 z) =
          Real.log 2 * ((logq 2 (P_poly U 4 z) - 4 * p * logq 2 z) -
                        (logq 2 (P_poly U 4 z₄) - 4 * p * logq 2 z₄)) := by
        unfold natKL
        have hterm : ∀ v : QuotD U 4,
            minorityTilt U 4 z₄ v * Real.log (minorityTilt U 4 z₄ v / minorityTilt U 4 z v) =
            minorityTilt U 4 z₄ v * (minorityCost v : ℝ) * (Real.log z₄ - Real.log z) +
            minorityTilt U 4 z₄ v * (Real.log (P_poly U 4 z) - Real.log (P_poly U 4 z₄)) := by
          intro v
          have hp1 := P_poly_pos U 4 hz₄_pos
          have hp2 := P_poly_pos U 4 hz
          have hdiv : minorityTilt U 4 z₄ v / minorityTilt U 4 z v =
              (z₄ ^ minorityCost v / z ^ minorityCost v) * (P_poly U 4 z / P_poly U 4 z₄) := by
            unfold minorityTilt; field_simp [hp1.ne', hp2.ne', (pow_pos hz _).ne']
          rw [hdiv, Real.log_mul (div_pos (pow_pos hz₄_pos _) (pow_pos hz _)).ne' (div_pos hp2 hp1).ne',
              Real.log_div (pow_pos hz₄_pos _).ne' (pow_pos hz _).ne',
              Real.log_div hp2.ne' hp1.ne', Real.log_pow, Real.log_pow]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hmean_z₄, (minorityTilt_isProbDist U 4 hz₄_pos).2]
        unfold logq; field_simp [hlog2_pos.ne']; ring
      rw [hKL_eq] at hKL; nlinarith
    apply le_antisymm
    · apply csInf_le
      · refine ⟨logq 2 (P_poly U 4 z₄) - 4 * p * logq 2 z₄, ?_⟩
        rintro _ ⟨z, hz, rfl⟩; exact hmin z hz.1
      · refine ⟨z₄, ⟨hz₄_pos, hz₄_lt1.le⟩, ?_⟩; norm_num
    · apply le_csInf
      · exact ⟨_, ⟨z₄, ⟨hz₄_pos, hz₄_lt1.le⟩, rfl⟩⟩
      · rintro _ ⟨z, hz, rfl⟩; exact hmin z hz.1
  have hH_ent : discEntropy 2 (minorityTilt U 4 z₄) = saddleEntropy U 4 p := by
    rw [hH_eq, discEntropy_eq_natEntropy_div]
    unfold natEntropy logq
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hPpos := P_poly_pos U 4 hz₄_pos
    have hterm : ∀ v : QuotD U 4,
        minorityTilt U 4 z₄ v * Real.log (minorityTilt U 4 z₄ v) =
        minorityTilt U 4 z₄ v * (minorityCost v : ℝ) * Real.log z₄ -
        minorityTilt U 4 z₄ v * Real.log (P_poly U 4 z₄) := by
      intro v; unfold minorityTilt
      rw [Real.log_div (pow_pos hz₄_pos _).ne' hPpos.ne', Real.log_pow]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean_z₄, (minorityTilt_isProbDist U 4 hz₄_pos).2]
    field_simp [hlog2_pos.ne']; ring
  have hH_pos : 0 < saddleEntropy U 4 p := by
    rw [← hH_ent, discEntropy_eq_natEntropy_div]
    apply div_pos _ (Real.log_pos (by norm_num))
    unfold natEntropy
    have hQpos : ∀ v : QuotD U 4, 0 < minorityTilt U 4 z₄ v := fun _ => div_pos (pow_pos hz₄_pos _) (P_poly_pos U 4 hz₄_pos)
    have hQlt1 : ∀ v : QuotD U 4, minorityTilt U 4 z₄ v < 1 := by
      intro v; unfold minorityTilt
      rw [div_lt_one (P_poly_pos U 4 hz₄_pos), hP4]
      have hle1 : z₄ ^ minorityCost v ≤ 1 := pow_le_one₀ hz₄_pos.le hz₄_lt1.le
      nlinarith
    have hneg : ∑ v : QuotD U 4, minorityTilt U 4 z₄ v * Real.log (minorityTilt U 4 z₄ v) < 0 :=
      Finset.sum_neg (fun v _ => mul_neg_of_pos_of_neg (hQpos v) (Real.log_neg (hQpos v) (hQlt1 v))) ⟨0, mem_univ 0⟩
    linarith
  have hH_lt3 : saddleEntropy U 4 p < 3 := by
    rw [← hH_ent, discEntropy_eq_natEntropy_div]
    have hlog2_pos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hlog2_pos]
    have hcard8 : Fintype.card (QuotD U 4) = 8 := by
      rw [Fintype.card_congr (quotDEquiv U 3).toEquiv]; simp [U, Fintype.card_pi, hq2]
    have hne_unif : minorityTilt U 4 z₄ ≠ fun _ => 1 / (Fintype.card (QuotD U 4) : ℝ) := by
      intro heq
      have h0 := congr_fun heq 0; rw [hcard8] at h0
      have hw0 : minorityCost (0 : QuotD U 4) = 0 := by
        change tupleMinorityCost (fun _ => (0 : Fin 1 → 𝔽)) = 0
        unfold tupleMinorityCost
        exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ (mem_univ 0)).trans (by simp [hammingDist_self]))
      unfold minorityTilt at h0; rw [hw0, pow_zero, hP4] at h0
      have hP_lt8 : 1 + 4 * z₄ + 3 * z₄ ^ 2 < 8 := by nlinarith
      have hP_pos : 0 < 1 + 4 * z₄ + 3 * z₄ ^ 2 := by positivity
      have : 1 + 4 * z₄ + 3 * z₄ ^ 2 = 8 := by field_simp [hP_pos.ne'] at h0; norm_cast at h0; linarith
      linarith
    have hlt := natEntropy_lt_log_card_of_ne_uniform (minorityTilt_isProbDist U 4 hz₄_pos) hne_unif
    rw [hcard8] at hlt
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log ((2 : ℕ) : ℝ) := by
      rw [show (8 : ℝ) = ((2 : ℕ) : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
    simpa [hlog8] using hlt
  -- Strict projection gap for `L = 3` via `proj_gap_of_line_gap`!
  have hproj_gap : ∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 4), V ≠ ⊥ → V ≠ ⊤ →
      ((Module.finrank 𝔽 V : ℝ) / 3) * saddleEntropy U 4 p < projEntropy (minorityTilt U 4 z₄) V := by
    let q_pair : ℝ := 2 * z₄ / (1 + 3 * z₄)
    let q_all : ℝ := 4 * z₄ / (1 + 4 * z₄ + 3 * z₄ ^ 2)
    have hqp_pos : 0 < q_pair := by positivity
    have hqp_lt_qa : q_pair < q_all := by
      dsimp only [q_pair, q_all]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hqa_lt_1mqp : q_all < 1 - q_pair := by
      dsimp only [q_pair, q_all]
      have h1 : 1 - 2 * z₄ / (1 + 3 * z₄) = (1 + z₄) / (1 + 3 * z₄) := by
        field_simp [(by positivity : (0 : ℝ) < 1 + 3 * z₄).ne']; ring
      rw [h1, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos (sub_pos.mpr hz₄_lt1)]
    -- First show `H / 3 < qEntropy 2 q_pair` via `natKL_pos_of_ne` between `Q_{z₄}` and `Bern(q_pair)^3`!
    have hpair_gt : saddleEntropy U 4 p / 3 < qEntropy 2 q_pair := by
      let P_Q : Bool × Bool × Bool → ℝ := fun t =>
        let s : ℕ := (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0)
        z₄ ^ (if s = 0 then 0 else if s = 2 then 2 else 1) / (1 + 4 * z₄ + 3 * z₄ ^ 2)
      let P_B : Bool × Bool × Bool → ℝ := fun t =>
        (if t.1 then q_pair else 1 - q_pair) * (if t.2.1 then q_pair else 1 - q_pair) *
        (if t.2.2 then q_pair else 1 - q_pair)
      have h1mqp_pos : 0 < 1 - q_pair := by linarith
      have hP4_pos : 0 < 1 + 4 * z₄ + 3 * z₄ ^ 2 := by positivity
      have hPQ : IsProbDist P_Q := by
        refine ⟨fun t => div_nonneg (pow_nonneg hz₄_pos.le _) hP4_pos.le, ?_⟩
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, P_Q, ↓reduceIte, Bool.false_eq_true]
        norm_num
        field_simp [hP4_pos.ne']; ring
      have hPB : IsProbDist P_B := by
        refine ⟨fun ⟨a, b, c⟩ => by cases a <;> cases b <;> cases c <;> simp [P_B] <;> positivity, ?_⟩
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, P_B, ↓reduceIte, Bool.false_eq_true]; ring
      have hPB_pos : ∀ t, 0 < P_B t := fun ⟨a, b, c⟩ => by
        cases a <;> cases b <;> cases c <;> simp [P_B] <;> positivity
      have hne_QB : P_Q ≠ P_B := by
        intro h
        have h100 := congr_fun h (true, false, false)
        have h111 := congr_fun h (true, true, true)
        have h110 := congr_fun h (true, true, false)
        simp only [P_Q, P_B, ↓reduceIte, Bool.false_eq_true] at h100 h111 h110
        -- `P_Q(1,0,0) = z₄ / P = P_Q(1,1,1)` forces `q_pair (1 - q_pair)^2 = q_pair^3`, so `1 - q_pair = q_pair`,
        -- hence `q_pair = 1/2`, contradicting `q_pair = 2 z₄ / (1 + 3 z₄) < 2 / 4 = 1 / 2`!
        have hqp_lt_half : q_pair < 1 / 2 := by
          dsimp only [q_pair]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hsq : (1 - q_pair) ^ 2 = q_pair ^ 2 := by
          have hmul : q_pair * (1 - q_pair) * (1 - q_pair) = q_pair * q_pair * q_pair := by
            norm_num at h100 h111; linarith
          have h1 : q_pair * (1 - q_pair) ^ 2 = q_pair * q_pair ^ 2 := by linarith
          exact mul_left_cancel₀ hqp_pos.ne' h1
        nlinarith
      have hKL_pos := natKL_pos_of_ne hPQ hPB hPB_pos hne_QB
      -- `natKL P_Q P_B = Real.log 2 * (3 * qEntropy 2 q_pair - saddleEntropy U 4 p)`!
      -- Because `P_Q` has marginals `q_pair` on all 3 coordinates and entropy `H_2(P_Q) = H`!
      have hKL_eq : natKL P_Q P_B = Real.log ((2 : ℕ) : ℝ) * (3 * qEntropy 2 q_pair - saddleEntropy U 4 p) := by
        rw [hH_eq, hP4 z₄]
        unfold natKL qEntropy logq
        have hlog2 : Real.log ((2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
        -- Expand `∑ t, P_Q t * log (P_Q t / P_B t) = ∑ t, P_Q t * log (P_Q t) - ∑ t, P_Q t * log (P_B t)`
        have hsplit : ∑ t : Bool × Bool × Bool, P_Q t * Real.log (P_Q t / P_B t) =
            (∑ t : Bool × Bool × Bool, P_Q t * Real.log (P_Q t)) -
            (∑ t : Bool × Bool × Bool, P_Q t * Real.log (P_B t)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro t _
          have hPQt_pos : 0 < P_Q t := div_pos (pow_pos hz₄_pos _) hP4_pos
          rw [Real.log_div hPQt_pos.ne' (hPB_pos t).ne']; ring
        rw [hsplit]
        have hPQ_ent : ∑ t : Bool × Bool × Bool, P_Q t * Real.log (P_Q t) =
            4 * p * Real.log z₄ - Real.log (1 + 4 * z₄ + 3 * z₄ ^ 2) := by
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type, Fintype.sum_bool, P_Q, ↓reduceIte, Bool.false_eq_true, pow_zero]
          norm_num
          simp only [one_div, Real.log_inv,
              Real.log_div hz₄_pos.ne' hP4_pos.ne',
              Real.log_div (pow_pos hz₄_pos 2).ne' hP4_pos.ne', Real.log_pow]
          have hmean4 : (4 * z₄ + 6 * z₄ ^ 2) / (1 + 4 * z₄ + 3 * z₄ ^ 2) = 4 * p := hz₄_eq
          have h1 : 4 * z₄ + 6 * z₄ ^ 2 = 4 * p * (1 + 4 * z₄ + 3 * z₄ ^ 2) :=
            (div_eq_iff hP4_pos.ne').mp hmean4
          have hP4_ne : 1 + 4 * z₄ + 3 * z₄ ^ 2 ≠ 0 := hP4_pos.ne'
          have h1' : (4 * z₄ + 6 * z₄ ^ 2) * Real.log z₄ =
              4 * p * (1 + 4 * z₄ + 3 * z₄ ^ 2) * Real.log z₄ := congr_arg (· * Real.log z₄) h1
          have hB' : ∀ a b : ℝ, a / (1 + 4 * z₄ + 3 * z₄ ^ 2) * b * (1 + 4 * z₄ + 3 * z₄ ^ 2) = a * b := fun a b => by
            rw [mul_right_comm, div_mul_cancel₀ _ hP4_ne]
          have hD : (1 + 4 * z₄ + 3 * z₄ ^ 2)⁻¹ * Real.log (1 + 4 * z₄ + 3 * z₄ ^ 2) * (1 + 4 * z₄ + 3 * z₄ ^ 2) =
              Real.log (1 + 4 * z₄ + 3 * z₄ ^ 2) := by
            rw [mul_right_comm, inv_mul_cancel₀ hP4_ne, one_mul]
          push_cast
          apply mul_right_cancel₀ hP4_ne
          conv_lhs => simp only [add_mul, sub_mul, mul_neg, neg_mul, hB', hD]
          rw [sub_mul]
          linarith [h1',
            show (4 * z₄ + 6 * z₄ ^ 2) * Real.log z₄ = 4 * (z₄ * Real.log z₄) + 3 * (z₄ ^ 2 * (2 * Real.log z₄)) by ring,
            show 4 * p * (1 + 4 * z₄ + 3 * z₄ ^ 2) * Real.log z₄ = 4 * p * Real.log z₄ * (1 + 4 * z₄ + 3 * z₄ ^ 2) by ring,
            show Real.log (1 + 4 * z₄ + 3 * z₄ ^ 2) * (1 + 4 * z₄ + 3 * z₄ ^ 2) =
              Real.log (1 + 4 * z₄ + 3 * z₄ ^ 2) + 4 * (z₄ * Real.log (1 + 4 * z₄ + 3 * z₄ ^ 2)) +
              3 * (z₄ ^ 2 * Real.log (1 + 4 * z₄ + 3 * z₄ ^ 2)) by ring]
        have hPB_cross : ∑ t : Bool × Bool × Bool, P_Q t * Real.log (P_B t) =
            3 * (q_pair * Real.log q_pair + (1 - q_pair) * Real.log (1 - q_pair)) := by
          have hlog3 : ∀ t : Bool × Bool × Bool,
              Real.log (P_B t) =
              (if t.1 then Real.log q_pair else Real.log (1 - q_pair)) +
              (if t.2.1 then Real.log q_pair else Real.log (1 - q_pair)) +
              (if t.2.2 then Real.log q_pair else Real.log (1 - q_pair)) := by
            rintro ⟨b1, b2, b3⟩
            dsimp only [P_B]
            have h1 : 0 < if b1 then q_pair else 1 - q_pair := by cases b1 <;> simp [hqp_pos, h1mqp_pos]
            have h2 : 0 < if b2 then q_pair else 1 - q_pair := by cases b2 <;> simp [hqp_pos, h1mqp_pos]
            have h3 : 0 < if b3 then q_pair else 1 - q_pair := by cases b3 <;> simp [hqp_pos, h1mqp_pos]
            rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']
            cases b1 <;> cases b2 <;> cases b3 <;> simp
          simp_rw [hlog3]
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type, Fintype.sum_bool, P_Q, ↓reduceIte, Bool.false_eq_true, pow_zero]
          norm_num
          have hqp_eq : q_pair = (2 * z₄ + 2 * z₄ ^ 2) / (1 + 4 * z₄ + 3 * z₄ ^ 2) := by
            dsimp only [q_pair]; rw [div_eq_div_iff (by positivity) hP4_pos.ne']; ring
          have h1mqp_eq : 1 - q_pair = (1 + 2 * z₄ + z₄ ^ 2) / (1 + 4 * z₄ + 3 * z₄ ^ 2) := by
            rw [hqp_eq, one_sub_div hP4_pos.ne']; ring
          have hrhs : 3 * (q_pair * Real.log q_pair + (1 - q_pair) * Real.log (1 - q_pair)) =
              3 * ((2 * z₄ + 2 * z₄ ^ 2) / (1 + 4 * z₄ + 3 * z₄ ^ 2) * Real.log q_pair +
                   (1 + 2 * z₄ + z₄ ^ 2) / (1 + 4 * z₄ + 3 * z₄ ^ 2) * Real.log (1 - q_pair)) := by
            rw [← hqp_eq, ← h1mqp_eq]
          rw [hrhs]
          ring
        rw [hPQ_ent, hPB_cross]
        have h2m1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
        rw [h2m1, Real.log_one, zero_div, mul_zero]
        field_simp [hlog2]; ring
      rw [hKL_eq] at hKL_pos
      have hlog2_pos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
      nlinarith
    have hall_gt : qEntropy 2 q_pair < qEntropy 2 q_all :=
      qEntropy2_lt_of_between hqp_pos hqp_lt_qa hqa_lt_1mqp
    have hline : ∀ u : zeroSumHyperplane 𝔽 4, u ≠ 0 →
        discEntropy (Fintype.card 𝔽) (minorityTilt U 4 z₄) / (3 : ℝ) <
          projEntropy (minorityTilt U 4 z₄) (Submodule.span 𝔽 {u}) := by
      intro u hu
      rw [projEntropy_line_binary hq2 (minorityTilt_isProbDist U 4 hz₄_pos) u hu, hq2, hH_ent]
      -- Compute `q_u`: it equals `q_pair` (if `u` has 2 ones) or `q_all` (if `u` has 4 ones)!
      have hqu_cases : (∑ v : QuotD U 4, if (pairingEV u v).1 0 = 1 then minorityTilt U 4 z₄ v else 0) = q_pair ∨
          (∑ v : QuotD U 4, if (pairingEV u v).1 0 = 1 then minorityTilt U 4 z₄ v else 0) = q_all := by
        have hsum_u : u.1 0 + u.1 1 + u.1 2 + u.1 3 = 0 := by
          have hmem : ∑ i : Fin 4, u.1 i = 0 := u.2
          rw [Fin.sum_univ_four] at hmem; exact hmem
        have hnz_u : u.1 0 ≠ 0 ∨ u.1 1 ≠ 0 ∨ u.1 2 ≠ 0 ∨ u.1 3 ≠ 0 := by
          by_contra h0; push Not at h0
          apply hu; apply Subtype.ext; funext i; fin_cases i <;> tauto
        rw [← Equiv.sum_comp (quotDEquiv U 3).symm.toEquiv]
        let eU : Bool ≃ U :=
          { toFun := fun b => ⟨fun _ => if b then 1 else 0, Submodule.mem_top⟩
            invFun := fun u => decide (u.1 0 = 1)
            left_inv := fun b => by cases b <;> simp
            right_inv := fun u => by
              apply Subtype.ext; funext j; fin_cases j
              rcases card2_zero_or_one hq2 (u.1 0) with h | h <;> simp [h] }
        let e3 : Bool × Bool × Bool ≃ (Fin 3 → U) :=
          { toFun := fun t i => match i with | ⟨0, _⟩ => eU t.1 | ⟨1, _⟩ => eU t.2.1 | ⟨2, _⟩ => eU t.2.2
            invFun := fun f => (eU.symm (f 0), eU.symm (f 1), eU.symm (f 2))
            left_inv := fun ⟨a, b, c⟩ => by simp
            right_inv := fun f => by funext i; fin_cases i <;> simp }
        rw [← Equiv.sum_comp e3]
        have h1p1 := card2_one_add_one hq2
        have hP4_pos : 0 < 1 + 4 * z₄ + 3 * z₄ ^ 2 := by positivity
        have hpair_val : ∀ t : Bool × Bool × Bool,
            (pairingEV u ((quotDEquiv U 3).symm (e3 t))).1 0 =
              u.1 0 * (if t.1 then 1 else 0) + u.1 1 * (if t.2.1 then 1 else 0) +
              u.1 2 * (if t.2.2 then 1 else 0) := by
          intro t
          rw [quotDEquiv_symm_eq]
          change (∑ i : Fin 4, u.1 i • (Fin.snoc (α := fun _ => U) (e3 t) 0 i)).1 0 = _
          rw [Submodule.coe_sum, Finset.sum_apply, Fin.sum_univ_four]
          have hs0 : (Fin.snoc (α := fun _ => U) (e3 t) 0) 0 = e3 t 0 := by
            rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]
          have hs1 : (Fin.snoc (α := fun _ => U) (e3 t) 0) 1 = e3 t 1 := by
            rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]
          have hs2 : (Fin.snoc (α := fun _ => U) (e3 t) 0) 2 = e3 t 2 := by
            rw [show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]
          have hs3 : (Fin.snoc (α := fun _ => U) (e3 t) 0) 3 = 0 := by
            rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
          rw [hs0, hs1, hs2, hs3]
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply,
            mul_zero, add_zero, e3, eU, Equiv.coe_fn_mk]
        have hcost_t : ∀ t : Bool × Bool × Bool,
            minorityCost ((quotDEquiv U 3).symm (e3 t)) =
              let s : ℕ := (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0)
              if s = 0 then 0 else if s = 2 then 2 else 1 := by
          intro t
          let x : Fin 4 → U := Fin.snoc (α := fun _ => U) (e3 t) 0
          have hs0 : x 0 = e3 t 0 := by
            dsimp only [x]; rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]
          have hs1 : x 1 = e3 t 1 := by
            dsimp only [x]; rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]
          have hs2 : x 2 = e3 t 2 := by
            dsimp only [x]; rw [show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]
          have hs3 : x 3 = 0 := by
            dsimp only [x]; rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
          rw [quotDEquiv_symm_eq]
          change tupleMinorityCost (fun i : Fin 4 => (x i).1) = _
          rw [tupleMinorityCost_eq_sum_coord, Fin.sum_univ_one]
          have hcnt0 : (univ.filter fun i : Fin 4 => (x i).1 0 = 0).card =
              (if t.1 then 0 else 1) + (if t.2.1 then 0 else 1) + (if t.2.2 then 0 else 1) + 1 := by
            rw [Finset.card_filter, Fin.sum_univ_four, hs0, hs1, hs2, hs3]
            rcases t with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [e3, eU, zero_ne_one, one_ne_zero]
          have hcnt1 : (univ.filter fun i : Fin 4 => (x i).1 0 = 1).card =
              (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) := by
            rw [Finset.card_filter, Fin.sum_univ_four, hs0, hs1, hs2, hs3]
            rcases t with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [e3, eU, zero_ne_one, one_ne_zero]
          have hsup : univ.sup' univ_nonempty (fun α : 𝔽 => (univ.filter fun i : Fin 4 => (x i).1 0 = α).card) =
              max (univ.filter fun i : Fin 4 => (x i).1 0 = 0).card
                  (univ.filter fun i : Fin 4 => (x i).1 0 = 1).card := by
            apply le_antisymm
            · rw [Finset.sup'_le_iff]; intro α _
              rcases card2_zero_or_one hq2 α with rfl | rfl
              · exact le_max_left _ _
              · exact le_max_right _ _
            · exact max_le
                (Finset.le_sup' (fun α : 𝔽 => (univ.filter fun i : Fin 4 => (x i).1 0 = α).card) (mem_univ 0))
                (Finset.le_sup' (fun α : 𝔽 => (univ.filter fun i : Fin 4 => (x i).1 0 = α).card) (mem_univ 1))
          dsimp only
          rw [hsup, hcnt0, hcnt1]
          cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> simp
        simp only [LinearEquiv.coe_toEquiv, Equiv.coe_fn_mk, hpair_val, minorityTilt, hcost_t, hP4]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        have hqp_eq : (2 * z₄ + 2 * z₄ ^ 2) / (1 + 4 * z₄ + 3 * z₄ ^ 2) = q_pair := by
          dsimp only [q_pair]; rw [div_eq_div_iff hP4_pos.ne' (by positivity)]; ring
        rcases card2_zero_or_one hq2 (u.1 0) with h0 | h0 <;>
        rcases card2_zero_or_one hq2 (u.1 1) with h1 | h1 <;>
        rcases card2_zero_or_one hq2 (u.1 2) with h2 | h2 <;>
        rcases card2_zero_or_one hq2 (u.1 3) with h3 | h3 <;>
        simp only [h0, h1, h2, h3, Bool.false_eq_true, mul_zero, zero_mul, one_mul, zero_add, add_zero, h1p1, zero_ne_one, one_ne_zero, ↓reduceIte] at hsum_u hnz_u ⊢
        -- All 16 cases are now closed by `exact absurd ...` or `left/right; norm_num; ring`!
        all_goals first
          | exact absurd hsum_u one_ne_zero
          | (exfalso; rcases hnz_u with h | h | h | h <;> exact h rfl)
          | (left; rw [← hqp_eq]; norm_num; ring; done)
          | (right; dsimp only [q_all]; norm_num; ring; done)
      rcases hqu_cases with h | h <;> rw [h]
      · exact hpair_gt
      · exact hpair_gt.trans hall_gt
    intro V hV0 hVtop
    have h := proj_gap_of_line_gap (r := 3) (by omega) (minorityTilt_isProbDist U 4 hz₄_pos)
      (minorityTilt_permAutD U z₄) hline V hV0 hVtop
    rwa [hq2, hH_ent] at h
  -- Strict affine-plane inequality: `h₂(2p) + 2p log₂ 3 < (2 / 3) H` via `psi_pos_L3`!
  have hplane_gap : qEntropy 2 (2 * p) + 2 * p * logq 2 3 < (2 / 3 : ℝ) * saddleEntropy U 4 p := by
    have hpsi := psi_pos_L3 hz₄_pos hz₄_lt1
    have hlog2_pos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    have hstep1 : logq 2 (1 + 3 * z₄ ^ ((4 : ℝ) / 3)) - 2 * p * logq 2 (z₄ ^ ((4 : ℝ) / 3)) <
        (2 / 3 : ℝ) * saddleEntropy U 4 p := by
      rw [hH_eq, hP4 z₄]
      unfold logq
      have hrpow_log : Real.log (z₄ ^ ((4 : ℝ) / 3)) = ((4 : ℝ) / 3) * Real.log z₄ :=
        Real.log_rpow hz₄_pos _
      rw [hrpow_log]
      have hdiv : ((1 / 2 : ℝ) * Real.log (1 + 3 * z₄ ^ ((4 : ℝ) / 3))) / Real.log ((2 : ℕ) : ℝ) <
          ((1 / 3 : ℝ) * Real.log (1 + 4 * z₄ + 3 * z₄ ^ 2)) / Real.log ((2 : ℕ) : ℝ) :=
        div_lt_div_of_pos_right hpsi hlog2_pos
      have hdiv' : Real.log (1 + 3 * z₄ ^ ((4 : ℝ) / 3)) / Real.log ((2 : ℕ) : ℝ) <
          (2 / 3 : ℝ) * (Real.log (1 + 4 * z₄ + 3 * z₄ ^ 2) / Real.log ((2 : ℕ) : ℝ)) := by
        linarith [hdiv,
          show (1 / 2 : ℝ) * Real.log (1 + 3 * z₄ ^ ((4 : ℝ) / 3)) / Real.log ((2 : ℕ) : ℝ) =
            (1 / 2 : ℝ) * (Real.log (1 + 3 * z₄ ^ ((4 : ℝ) / 3)) / Real.log ((2 : ℕ) : ℝ)) by ring,
          show (1 / 3 : ℝ) * Real.log (1 + 4 * z₄ + 3 * z₄ ^ 2) / Real.log ((2 : ℕ) : ℝ) =
            (1 / 3 : ℝ) * (Real.log (1 + 4 * z₄ + 3 * z₄ ^ 2) / Real.log ((2 : ℕ) : ℝ)) by ring]
      have hterm : (2 / 3 : ℝ) * (4 * p * (Real.log z₄ / Real.log ((2 : ℕ) : ℝ))) =
          2 * p * (((4 : ℝ) / 3) * Real.log z₄ / Real.log ((2 : ℕ) : ℝ)) := by ring
      linarith [hdiv', hterm]
    -- Show `h₂(2p) + 2p log₂ 3 ≤ log₂(1 + 3 u) - 2p log₂ u` for `u = z₄^{4/3} > 0`!
    -- Notice this is literally `prop_small_L2` at `p' = 2p / 3 ∈ (0, 5/24) ⊂ (0, 1/4)`!!
    have hp'_pos : 0 < 2 * p / 3 := by linarith
    have hp'_lt : 2 * p / 3 < 1 / 4 := by linarith
    have hL2 := prop_small_L2 hq2 hp'_pos hp'_lt
    have hH_L2 : saddleEntropy U 3 (2 * p / 3) = qEntropy 2 (2 * p) + 2 * p * logq 2 3 := by
      have h1 := hL2.2.2.2.1
      have h3 : 3 * (2 * p / 3) = 2 * p := by ring
      rwa [h3] at h1
    have hmin_u : qEntropy 2 (2 * p) + 2 * p * logq 2 3 ≤
        logq 2 (1 + 3 * z₄ ^ ((4 : ℝ) / 3)) - 2 * p * logq 2 (z₄ ^ ((4 : ℝ) / 3)) := by
      rw [← hH_L2]
      unfold saddleEntropy; rw [hq2]
      have hu_pos : 0 < z₄ ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hz₄_pos _
      have hu_le1 : z₄ ^ ((4 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hz₄_pos.le hz₄_lt1.le (by norm_num)
      have hP3_u : P_poly U 3 (z₄ ^ ((4 : ℝ) / 3)) = 1 + 3 * z₄ ^ ((4 : ℝ) / 3) := hL2.1 _
      have hcast : ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (2 * p / 3) = 2 * p := by norm_num; ring
      have hbdd : BddBelow ((fun z : ℝ =>
          logq 2 (P_poly U 3 z) - ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (2 * p / 3) * logq 2 z) '' Set.Ioc (0 : ℝ) 1) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have h1 : 1 ≤ P_poly U 3 z := by rw [hL2.1 z]; linarith [hz.1]
        have h2 : 0 ≤ logq 2 (P_poly U 3 z) := div_nonneg (Real.log_nonneg h1) hlog2_pos.le
        have h3 : logq 2 z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hz.1.le hz.2) hlog2_pos.le
        rw [hcast]; nlinarith
      have hle := csInf_le hbdd ⟨z₄ ^ ((4 : ℝ) / 3), ⟨hu_pos, hu_le1⟩, rfl⟩
      exact hle.trans_eq (by dsimp only; rw [hP3_u, hcast])
    exact hmin_u.trans_lt hstep1
  -- Exponential decay of smaller-rank (affine plane) lists for `L = 3`!
  have hsr_L3 : ∃ c' : ℝ, 0 < c' ∧ ∀ C_win ≥ (0 : ℝ), ∃ C' : ℝ, 0 < C' ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), k ≤ m →
        (k : ℝ) ≤ thresholdDim U 3 p m + C_win * logq 2 (m : ℝ) →
        (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := 3) U p C).card : ℝ) /
          ((kSubspaces U m k).card : ℝ) ≤ C' * Real.exp (-c' * (m : ℝ)) := by
    let gap : ℝ := (2 / 3 : ℝ) * saddleEntropy U 4 p - (qEntropy 2 (2 * p) + 2 * p * logq 2 3)
    have hgap_pos : 0 < gap := sub_pos.mpr hplane_gap
    have hlog2_pos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    let c' : ℝ := (gap / 2) * Real.log 2
    refine ⟨c', by positivity, ?_⟩
    intro C_win hC_win
    let u_opt : ℝ := 2 * p / (3 * (1 - 2 * p))
    have h1m2p : 0 < 1 - 2 * p := by linarith
    have hu_pos : 0 < u_opt := by positivity
    have hu_lt1 : u_opt < 1 := by dsimp only [u_opt]; rw [div_lt_one (by positivity)]; linarith
    -- Absorb the `O(log m)` window term into `M_win * 2^{-(gap / 2) * m}`
    let W_log : ℝ := 2 * ((parityExp 2 3 + 1) / 3 + C_win)
    have hW_log_nn : 0 ≤ W_log := by dsimp only [W_log, parityExp]; split_ifs <;> positivity
    let α : ℝ := (gap * Real.log ((2 : ℕ) : ℝ)) / (4 * (W_log + 1))
    have hα_pos : 0 < α := by positivity
    let C_exp : ℝ := (W_log / Real.log ((2 : ℕ) : ℝ)) * (-Real.log α)
    let M_win : ℝ := (2 : ℝ) ^ C_exp
    have hM_win : ∀ m : ℕ, 1 ≤ m →
        (2 : ℝ) ^ (W_log * logq 2 (m : ℝ) - gap * (m : ℝ)) ≤ M_win * (2 : ℝ) ^ (-(gap / 2) * (m : ℝ)) := by
      intro m hm
      dsimp only [M_win]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hm_pos : (0 : ℝ) < m := by positivity
      have hlog_le : Real.log (m : ℝ) ≤ α * (m : ℝ) - Real.log α := by
        have h1 := Real.log_le_sub_one_of_pos (mul_pos hα_pos hm_pos)
        rw [Real.log_mul hα_pos.ne' hm_pos.ne'] at h1; linarith
      have h1 : W_log * logq 2 (m : ℝ) ≤ (W_log / Real.log ((2 : ℕ) : ℝ)) * (α * (m : ℝ)) + C_exp := by
        unfold logq; dsimp only [C_exp]
        have hrew : W_log * (Real.log (m : ℝ) / Real.log ((2 : ℕ) : ℝ)) =
            (W_log / Real.log ((2 : ℕ) : ℝ)) * Real.log (m : ℝ) := by ring
        rw [hrew]
        have hle := mul_le_mul_of_nonneg_left hlog_le (div_nonneg hW_log_nn hlog2_pos.le)
        linarith
      have h2 : (W_log / Real.log ((2 : ℕ) : ℝ)) * (α * (m : ℝ)) ≤ (gap / 4) * (m : ℝ) := by
        dsimp only [α]
        have hrew : (W_log / Real.log ((2 : ℕ) : ℝ)) * ((gap * Real.log ((2 : ℕ) : ℝ)) / (4 * (W_log + 1)) * (m : ℝ)) =
            (W_log / (W_log + 1)) * ((gap / 4) * (m : ℝ)) := by
          field_simp [hlog2_pos.ne', (by positivity : (0 : ℝ) < W_log + 1).ne']
        rw [hrew]; exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      have h3 : (gap / 4) * (m : ℝ) - gap * (m : ℝ) ≤ -(gap / 2) * (m : ℝ) := by nlinarith
      linarith
    let C' : ℝ := u_opt⁻¹ ^ 2 * M_win
    refine ⟨C', by positivity, ?_⟩
    intro m hm k hk_le hk_win
    let R : ℕ := Nat.floor (p * ((1 : ℕ) * m : ℝ))
    -- Every `C` with `HasSmallerRankList (L := 3) U p C` contains linearly independent `u, v ∈ C`
    -- with `|(supp u) ∪ (supp v)| ≤ 2 * R`!
    let S_uv : Finset ((Fin m → U) × (Fin m → U)) := univ.filter fun uv =>
      LinearIndependent 𝔽 (fun b : Bool => if b then uv.1 else uv.2) ∧
      (univ.filter fun i : Fin m => (uv.1 i).1 0 ≠ 0 ∨ (uv.2 i).1 0 ≠ 0).card ≤ 2 * R
    have hsub_C : ((kSubspaces U m k).filter fun C => HasSmallerRankList (L := 3) U p C) ⊆
        S_uv.biUnion (fun uv => (kSubspaces U m k).filter fun C =>
          Submodule.span 𝔽 {uv.1, uv.2} ≤ C) := by
      intro C hC
      simp only [mem_filter] at hC
      obtain ⟨y, c, hc_inj, hc_mem, hc_dist, hrank_lt⟩ := hC.2
      let W := Submodule.span 𝔽 (Set.range fun i : Fin 3 => c i.castSucc - c (Fin.last 3))
      -- `4 ≤ |W| = 2^{dim W}` forces `dim W = 2`!
      have hcard_W : 4 ≤ Fintype.card W := by
        have hmem : ∀ i : Fin 4, c i - c (Fin.last 3) ∈ W := by
          intro i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · exact Submodule.subset_span ⟨j, rfl⟩
          · rw [sub_self]; exact W.zero_mem
        have h1 := Fintype.card_le_of_injective (fun i : Fin 4 => (⟨c i - c (Fin.last 3), hmem i⟩ : W))
          (fun i₁ i₂ heq => hc_inj (sub_left_injective (congr_arg Subtype.val heq)))
        simpa using h1
      rw [Module.card_eq_pow_finrank (K := 𝔽) (V := W), hq2] at hcard_W
      have hdim2 : Module.finrank 𝔽 W = 2 := by
        have hlt3 : Module.finrank 𝔽 W < 3 := hrank_lt
        have hge2 : 2 ≤ Module.finrank 𝔽 W := by
          by_contra hlt2
          have : Module.finrank 𝔽 W ≤ 1 := by omega
          have : 2 ^ Module.finrank 𝔽 W ≤ 2 := (Nat.pow_le_pow_right (by norm_num) this).trans (by norm_num)
          omega
        omega
      letI : Module.Free 𝔽 W := Module.Free.of_divisionRing 𝔽 W
      let bas := Module.finBasisOfFinrankEq 𝔽 W hdim2
      let u : Fin m → U := (bas 0).1
      let v : Fin m → U := (bas 1).1
      have hu_mem : u ∈ W := (bas 0).2
      have hv_mem : v ∈ W := (bas 1).2
      have hW_le_C : W ≤ C := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact C.sub_mem (hc_mem i.castSucc) (hc_mem (Fin.last 3))
      have hli_uv : LinearIndependent 𝔽 (fun b : Bool => if b then u else v) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hlin : g true • bas 0 + g false • bas 1 = 0 := by
          apply Subtype.ext; simpa [Fintype.sum_bool, u, v] using hg
        have hrepr := congr_arg bas.repr hlin
        rw [map_add, LinearEquiv.map_smul, LinearEquiv.map_smul, bas.repr_self, bas.repr_self, bas.repr.map_zero] at hrepr
        intro b; cases b
        · have h1 := congr_arg (fun f => f 1) hrepr; simpa [Finsupp.single_apply] using h1
        · have h0 := congr_arg (fun f => f 0) hrepr; simpa [Finsupp.single_apply] using h0
      -- Since `|W| = 4`, the 4 distinct elements `c i - c 3 ∈ W` are ALL of `W = {0, u, v, u + v}`!
      have hsurj_W : ∀ w : W, ∃ i : Fin 4, c i - c (Fin.last 3) = w.1 := by
        let f : Fin 4 → W := fun i => ⟨c i - c (Fin.last 3), by
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · exact Submodule.subset_span ⟨j, rfl⟩
          · rw [sub_self]; exact W.zero_mem⟩
        have hfinj : Function.Injective f := fun i₁ i₂ heq =>
          hc_inj (sub_left_injective (congr_arg Subtype.val heq))
        have hcard_eq : Fintype.card (Fin 4) = Fintype.card W := by
          rw [Fintype.card_fin, Module.card_eq_pow_finrank (K := 𝔽) (V := W), hq2, hdim2]; norm_num
        have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩
        intro w; obtain ⟨i, hi⟩ := hbij.2 w; exact ⟨i, congr_arg Subtype.val hi⟩
      -- Therefore `2 * |supp(u) ∪ supp(v)| ≤ ∑_{i : Fin 4} d_H(c i, y) ≤ 4 * R`!
      have hsupp_le : (univ.filter fun i : Fin m => (u i).1 0 ≠ 0 ∨ (v i).1 0 ≠ 0).card ≤ 2 * R := by
        have hsum_4R : ∑ i : Fin 4, blockHammingDist (embedBlock U (c i)) y ≤ 4 * R := by
          calc ∑ i : Fin 4, blockHammingDist (embedBlock U (c i)) y
              ≤ ∑ _i : Fin 4, R := Finset.sum_le_sum fun i _ => hc_dist i
            _ = 4 * R := by simp
        -- Biject `Fin 4` with `{0, u, v, u + v}`!
        obtain ⟨i0, hi0⟩ := hsurj_W 0
        obtain ⟨i1, hi1⟩ := hsurj_W (bas 0)
        obtain ⟨i2, hi2⟩ := hsurj_W (bas 1)
        obtain ⟨i3, hi3⟩ := hsurj_W (bas 0 + bas 1)
        have h1p1 := card2_one_add_one hq2
        have hbij_W : ∑ i : Fin 4, blockHammingDist (embedBlock U (c i)) y =
            ∑ w : W, blockHammingDist (fun j => (w.1 j).1 + (c (Fin.last 3) j).1) y := by
          let f : Fin 4 → W := fun i => ⟨c i - c (Fin.last 3), by
            rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
            · exact Submodule.subset_span ⟨j, rfl⟩
            · rw [sub_self]; exact W.zero_mem⟩
          have hfinj : Function.Injective f := fun i₁ i₂ heq =>
            hc_inj (sub_left_injective (congr_arg Subtype.val heq))
          have hcard_eq : Fintype.card (Fin 4) = Fintype.card W := by
            rw [Fintype.card_fin, Module.card_eq_pow_finrank (K := 𝔽) (V := W), hq2, hdim2]; norm_num
          let eW : Fin 4 ≃ W := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)
          rw [← Equiv.sum_comp eW]
          apply Finset.sum_congr rfl; intro i _
          congr 1; funext j; simp [eW, f, embedBlock]
        rw [hbij_W] at hsum_4R
        -- Swap sums over `w : W` and `j : Fin m`: at each `j ∈ supp(u) ∪ supp(v)`, contribution is `2`!
        unfold blockHammingDist blockHammingWt at hsum_4R
        rw [Finset.sum_comm] at hsum_4R
        have hper_j : ∀ j : Fin m,
            (if (u j).1 0 ≠ 0 ∨ (v j).1 0 ≠ 0 then 2 else 0) ≤
            ∑ w : W, hammingDist ((w.1 j).1 + (c (Fin.last 3) j).1) (y j) := by
          intro j
          split_ifs with hj
          · -- Map `Bool × Bool ≃ W` via `(a, b) ↦ (if a then bas 0 else 0) + (if b then bas 1 else 0)`!
            let e2W : Bool × Bool ≃ W :=
              { toFun := fun ab => (if ab.1 then (1 : 𝔽) else 0) • bas 0 + (if ab.2 then (1 : 𝔽) else 0) • bas 1
                invFun := fun w => (decide (bas.repr w 0 = 1), decide (bas.repr w 1 = 1))
                left_inv := fun ⟨a, b⟩ => by
                  cases a <;> cases b <;> simp [map_add, map_smul, bas.repr_self]
                right_inv := fun w => by
                  have hrep := bas.sum_repr w
                  rw [Fin.sum_univ_two] at hrep
                  rw [← hrep]
                  rcases card2_zero_or_one hq2 (bas.repr w 0) with h0 | h0 <;>
                  rcases card2_zero_or_one hq2 (bas.repr w 1) with h1 | h1 <;>
                  simp [h0, h1] }
            rw [← Equiv.sum_comp e2W]
            simp only [Fintype.sum_prod_type, Fintype.sum_bool, e2W, Equiv.coe_fn_mk]
            have hhd : ∀ z : Fin 1 → 𝔽, hammingDist z (y j) = if z 0 = y j 0 then 0 else 1 := by
              intro z; unfold hammingDist hammingWt; rw [Finset.card_filter, Fin.sum_univ_one]
              by_cases h : z 0 = y j 0
              · simp [h]
              · simp [h, sub_ne_zero.mpr h]
            simp_rw [hhd]
            rcases card2_zero_or_one hq2 ((u j).1 0) with hu | hu <;>
            rcases card2_zero_or_one hq2 ((v j).1 0) with hv | hv <;>
            rcases card2_zero_or_one hq2 ((c 3 j).1 0) with hc | hc <;>
            rcases card2_zero_or_one hq2 (y j 0) with hy | hy <;>
            simp [u, v, hu, hv, hc, hy, h1p1] at hj ⊢
          · exact Nat.zero_le _
        have h2supp : 2 * (univ.filter fun j : Fin m => (u j).1 0 ≠ 0 ∨ (v j).1 0 ≠ 0).card ≤ 4 * R := by
          calc 2 * (univ.filter fun j : Fin m => (u j).1 0 ≠ 0 ∨ (v j).1 0 ≠ 0).card
              = ∑ j : Fin m, if (u j).1 0 ≠ 0 ∨ (v j).1 0 ≠ 0 then 2 else 0 := by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ j : Fin m, ∑ w : W, hammingDist ((w.1 j).1 + (c (Fin.last 3) j).1) (y j) :=
                Finset.sum_le_sum fun j _ => hper_j j
            _ ≤ 4 * R := hsum_4R
        omega
      refine mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, hli_uv, hsupp_le⟩, mem_filter.mpr ⟨hC.1, ?_⟩⟩
      rw [Submodule.span_le]; intro x hx; rcases hx with rfl | rfl
      · exact hW_le_C hu_mem
      · exact hW_le_C hv_mem
    -- Bound `|S_uv| ≤ (1 + 3 u_opt)^m * u_opt^{-2 R} ≤ u_opt^{-2} * 2^{m (h₂(2p) + 2p log₂ 3)}`!
    have hSuv_card : (S_uv.card : ℝ) ≤ u_opt⁻¹ ^ 2 * (2 : ℝ) ^ ((m : ℝ) * (qEntropy 2 (2 * p) + 2 * p * logq 2 3)) := by
      -- Sum `u_opt^{|supp(u) ∪ supp(v)|}` over all `(u, v)` equals `(1 + 3 u_opt)^m`!
      have hsum_all : (∑ uv : (Fin m → U) × (Fin m → U),
            u_opt ^ (univ.filter fun i : Fin m => (uv.1 i).1 0 ≠ 0 ∨ (uv.2 i).1 0 ≠ 0).card) =
          (1 + 3 * u_opt) ^ m := by
        let e_pair : ((Fin m → U) × (Fin m → U)) ≃ (Fin m → U × U) :=
          { toFun := fun uv i => (uv.1 i, uv.2 i)
            invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp e_pair.symm]
        have hrew : ∀ f : Fin m → U × U,
            u_opt ^ (univ.filter fun i : Fin m => ((e_pair.symm f).1 i).1 0 ≠ 0 ∨ ((e_pair.symm f).2 i).1 0 ≠ 0).card =
            ∏ i : Fin m, if (f i).1.1 0 ≠ 0 ∨ (f i).2.1 0 ≠ 0 then u_opt else 1 := by
          intro f; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl
        simp_rw [hrew]
        rw [← Fintype.prod_sum (fun (_ : Fin m) (p_u : U × U) => if p_u.1.1 0 ≠ 0 ∨ p_u.2.1 0 ≠ 0 then u_opt else 1)]
        have hblk : ∀ _i : Fin m,
            (∑ p_u : U × U, if p_u.1.1 0 ≠ 0 ∨ p_u.2.1 0 ≠ 0 then u_opt else 1) = 1 + 3 * u_opt := by
          intro _
          let eU : Bool ≃ U :=
            { toFun := fun b => ⟨fun _ => if b then 1 else 0, Submodule.mem_top⟩
              invFun := fun u => decide (u.1 0 = 1)
              left_inv := fun b => by cases b <;> simp
              right_inv := fun u => by
                apply Subtype.ext; funext j; fin_cases j
                rcases card2_zero_or_one hq2 (u.1 0) with h | h <;> simp [h] }
          rw [← Equiv.sum_comp (Equiv.prodCongr eU eU)]
          simp only [Fintype.sum_prod_type, Fintype.sum_bool, Equiv.prodCongr_apply, Prod.map_apply, eU, Equiv.coe_fn_mk]
          simp [zero_ne_one, one_ne_zero]; ring
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hblk ⟨0, by omega⟩]
      have hR_le : (R : ℝ) ≤ p * (m : ℝ) := by
        dsimp only [R]
        have hle := Nat.floor_le (by positivity : 0 ≤ p * ((1 : ℕ) * m : ℝ))
        simpa only [Nat.cast_one, one_mul] using hle
      have h1p3u : 1 + 3 * u_opt = 1 / (1 - 2 * p) := by
        dsimp only [u_opt]; field_simp [h1m2p.ne']; ring
      have hpow_eq : (1 + 3 * u_opt) ^ m * u_opt ^ (-(2 * p * (m : ℝ))) =
          (2 : ℝ) ^ ((m : ℝ) * (qEntropy 2 (2 * p) + 2 * p * logq 2 3)) := by
        rw [← Real.rpow_natCast (1 + 3 * u_opt) m, Real.rpow_def_of_pos (by positivity),
            Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
        congr 1
        rw [h1p3u, Real.log_div one_ne_zero h1m2p.ne', Real.log_one, zero_sub]
        have hlogu : Real.log u_opt = Real.log (2 * p) - Real.log 3 - Real.log (1 - 2 * p) := by
          dsimp only [u_opt]
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) h1m2p.ne']; ring
        rw [hlogu]; unfold qEntropy logq
        have h2m1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
        rw [h2m1, Real.log_one, zero_div, mul_zero]
        field_simp [hlog2_pos.ne']; ring
      have huR : u_opt ^ (-((2 * R : ℕ) : ℝ)) ≤ u_opt⁻¹ ^ 2 * u_opt ^ (-(2 * p * (m : ℝ))) := by
        rw [← Real.rpow_natCast u_opt⁻¹ 2, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le, ← Real.rpow_add hu_pos]
        apply Real.rpow_le_rpow_of_exponent_ge hu_pos hu_lt1.le
        push_cast; linarith
      calc (S_uv.card : ℝ)
          = ∑ _uv ∈ S_uv, (1 : ℝ) := by simp
        _ ≤ ∑ uv ∈ S_uv, u_opt ^ (-((2 * R : ℕ) : ℝ)) *
              u_opt ^ (univ.filter fun i : Fin m => (uv.1 i).1 0 ≠ 0 ∨ (uv.2 i).1 0 ≠ 0).card := by
            apply Finset.sum_le_sum; intro uv huv
            have hle := (mem_filter.mp huv).2.2
            rw [← Real.rpow_natCast u_opt, ← Real.rpow_add hu_pos]
            exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos hu_lt1.le (by
              have : ((univ.filter fun i : Fin m => (uv.1 i).1 0 ≠ 0 ∨ (uv.2 i).1 0 ≠ 0).card : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by
                exact_mod_cast hle
              linarith)
        _ ≤ ∑ uv : (Fin m → U) × (Fin m → U), u_opt ^ (-((2 * R : ℕ) : ℝ)) *
              u_opt ^ (univ.filter fun i : Fin m => (uv.1 i).1 0 ≠ 0 ∨ (uv.2 i).1 0 ≠ 0).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (Real.rpow_pos_of_pos hu_pos _).le (pow_nonneg hu_pos.le _)
        _ = u_opt ^ (-((2 * R : ℕ) : ℝ)) * (1 + 3 * u_opt) ^ m := by rw [← Finset.mul_sum, hsum_all]
        _ ≤ (u_opt⁻¹ ^ 2 * u_opt ^ (-(2 * p * (m : ℝ)))) * (1 + 3 * u_opt) ^ m :=
            mul_le_mul_of_nonneg_right huR (by positivity)
        _ = u_opt⁻¹ ^ 2 * ((1 + 3 * u_opt) ^ m * u_opt ^ (-(2 * p * (m : ℝ)))) := by ring
        _ = u_opt⁻¹ ^ 2 * (2 : ℝ) ^ ((m : ℝ) * (qEntropy 2 (2 * p) + 2 * p * logq 2 3)) := by rw [hpow_eq]
    -- Each `uv ∈ S_uv` spans a 2-dim subspace `W_uv ≤ C` with probability `≤ 2^{-2 (m - k)}`!
    have hdim_Um : Module.finrank 𝔽 (Fin m → U) = m := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have : Module.finrank 𝔽 U = 1 := by simp [U]
      rw [this, mul_one]
    have hper_uv : ∀ uv ∈ S_uv,
        (((kSubspaces U m k).filter fun C => Submodule.span 𝔽 {uv.1, uv.2} ≤ C).card : ℝ) /
          ((kSubspaces U m k).card : ℝ) ≤ (2 : ℝ) ^ (-(((m - k : ℕ) : ℝ) * 2)) := by
      intro uv huv
      have hli := (mem_filter.mp huv).2.1
      have hspan_eq : Submodule.span 𝔽 ({uv.1, uv.2} : Set (Fin m → U)) =
          Submodule.span 𝔽 (Set.range fun b : Bool => if b then uv.1 else uv.2) := by
        congr 1; ext x; simp [or_comm]
      have hdim2 : Module.finrank 𝔽 (Submodule.span 𝔽 ({uv.1, uv.2} : Set (Fin m → U))) = 2 := by
        rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_bool]
      have hincl := subspace_incl_prob_le (V := Fin m → U) (k := k) (ℓ := 2)
        (by rw [hdim_Um]; exact hk_le) (Submodule.span 𝔽 {uv.1, uv.2}) hdim2
      rw [hdim_Um, hq2] at hincl
      have hfilt : ((kSubspaces U m k).filter fun C => Submodule.span 𝔽 {uv.1, uv.2} ≤ C) =
          (univ.filter fun C : Submodule 𝔽 (Fin m → U) => Module.finrank 𝔽 C = k ∧ Submodule.span 𝔽 {uv.1, uv.2} ≤ C) := by
        ext C; simp [kSubspaces, and_assoc]
      rw [hfilt]
      refine le_trans (le_of_eq ?_) (hincl.trans_eq (by norm_cast))
      exact congrArg₂ (· / ·)
        (congrArg Nat.cast (congrArg Finset.card (by ext C; simp)))
        (congrArg Nat.cast (congrArg Finset.card (by unfold kSubspaces; ext C; simp)))
    have hcard_union := (Finset.card_le_card hsub_C).trans Finset.card_biUnion_le
    have hmk_ge : (m : ℝ) * (saddleEntropy U 4 p / 3) - ((parityExp 2 3 + 1) / 3 + C_win) * logq 2 (m : ℝ) ≤
        ((m - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk_le]
      unfold thresholdDim at hk_win
      rw [hq2, show Module.finrank 𝔽 U = 1 by simp [U]] at hk_win
      push_cast at hk_win
      have hlogm_nn : 0 ≤ logq 2 (m : ℝ) := div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) hlog2_pos.le
      linarith
    have hexp_le : (m : ℝ) * (qEntropy 2 (2 * p) + 2 * p * logq 2 3) + (-(((m - k : ℕ) : ℝ) * 2)) ≤
        W_log * logq 2 (m : ℝ) - gap * (m : ℝ) := by
      dsimp only [W_log, gap]; linarith
    have hpow_exp : (2 : ℝ) ^ (-(gap / 2) * (m : ℝ)) = Real.exp (-c' * (m : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp only [c']; ring
    calc (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := 3) U p C).card : ℝ) /
          ((kSubspaces U m k).card : ℝ)
        ≤ (∑ uv ∈ S_uv, (((kSubspaces U m k).filter fun C => Submodule.span 𝔽 {uv.1, uv.2} ≤ C).card : ℝ)) /
            ((kSubspaces U m k).card : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_union) (Nat.cast_nonneg _)
      _ = ∑ uv ∈ S_uv, (((kSubspaces U m k).filter fun C => Submodule.span 𝔽 {uv.1, uv.2} ≤ C).card : ℝ) /
            ((kSubspaces U m k).card : ℝ) := Finset.sum_div _ _ _
      _ ≤ ∑ _uv ∈ S_uv, (2 : ℝ) ^ (-(((m - k : ℕ) : ℝ) * 2)) := Finset.sum_le_sum hper_uv
      _ = (S_uv.card : ℝ) * (2 : ℝ) ^ (-(((m - k : ℕ) : ℝ) * 2)) := by simp
      _ ≤ (u_opt⁻¹ ^ 2 * (2 : ℝ) ^ ((m : ℝ) * (qEntropy 2 (2 * p) + 2 * p * logq 2 3))) *
            (2 : ℝ) ^ (-(((m - k : ℕ) : ℝ) * 2)) :=
          mul_le_mul_of_nonneg_right hSuv_card (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = u_opt⁻¹ ^ 2 * (2 : ℝ) ^ ((m : ℝ) * (qEntropy 2 (2 * p) + 2 * p * logq 2 3) + (-(((m - k : ℕ) : ℝ) * 2))) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ u_opt⁻¹ ^ 2 * (M_win * (2 : ℝ) ^ (-(gap / 2) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans (hM_win m hm)) (by positivity)
      _ = C' * Real.exp (-c' * (m : ℝ)) := by rw [hpow_exp]; dsimp only [C']; ring
  -- Uniqueness of `z₄ ∈ (0, 1)` via `minorityTilt_mean_strictMono`!
  refine ⟨hP4, ⟨z₄, ⟨hz₄_mem, hmean_z₄, hH_eq, hH_ent, hH_pos, hH_lt3, hproj_gap⟩, ?_⟩, hplane_gap, hsr_L3⟩
  rintro z' ⟨hz'_mem, hmean_z', _, _, _, _, _⟩
  obtain ⟨hμ_strict, _⟩ := minorityTilt_mean_strictMono (t := 4) (by omega) U hd
  have hlog_eq : Real.log z' = Real.log z₄ := by
    apply hμ_strict.injective
    change ∑ v : QuotD U 4, minorityTilt U 4 (Real.exp (Real.log z')) v * (minorityCost v : ℝ) =
      ∑ v : QuotD U 4, minorityTilt U 4 (Real.exp (Real.log z₄)) v * (minorityCost v : ℝ)
    rw [Real.exp_log hz'_mem.1, Real.exp_log hz₄_pos, hmean_z', hmean_z₄]
  have := congr_arg Real.exp hlog_eq
  rwa [Real.exp_log hz'_mem.1, Real.exp_log hz₄_pos] at this

end SmallL

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve
