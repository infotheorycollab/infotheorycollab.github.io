import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SparsePackingABGMM
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.HeteroFinnerLemma

/-! Hoeffding's upper tail for a count of signed fair bits. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A sum of independent signed fair-bit indicators has the same upper tail
bound as a binomial variable with success probability one half. -/
theorem fair_bit_count_upper {X : Type*} [Fintype X] (s : Finset X)
    (want : X → Bool) {a : ℝ} (ha : 0 ≤ a) (hs : 0 < s.card) :
    boolProb X (fun ω => (s.card : ℝ) / 2 + a <
      ((s.filter (fun e => ω e = want e)).card : ℝ)) ≤
      Real.exp (-(2 * a ^ 2 / (s.card : ℝ))) := by
  let c : ℝ := s.card
  let t := 2 * a / c
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast hs
  have ht : 0 ≤ t := by positivity
  let sign (ω : X → Bool) (e : X) : ℝ := if ω e = want e then 1 else -1
  let g (e : X) (b : Bool) : ℝ :=
    if e ∈ s then Real.exp (t * (if b = want e then 1 else -1)) else 1
  have hg (e : X) :
      g e false + g e true ≤ 2 * (if e ∈ s then Real.exp (t ^ 2 / 2) else 1) := by
    by_cases he : e ∈ s
    · cases h : want e <;>
        simpa [g, he, h, add_comm] using exp_neg_add_exp_le t
    · norm_num [g, he]
  have hprod (ω : X → Bool) : Real.exp (t * ∑ e ∈ s, sign ω e) =
      ∏ e : X, g e (ω e) := by
    rw [Finset.mul_sum, Real.exp_sum]
    have hf : Finset.univ.filter (· ∈ s) = s := by ext e; simp
    rw [← hf, Finset.prod_filter]
  have hmoment :
      (∑ ω : X → Bool, Real.exp (t * ∑ e ∈ s, sign ω e)) ≤
        (2 : ℝ) ^ (Fintype.card X) * Real.exp (c * (t ^ 2 / 2)) := by
    simp_rw [hprod]
    rw [← Fintype.prod_sum g]
    have hpos (e : X) : 0 ≤ ∑ b : Bool, g e b :=
      Finset.sum_nonneg fun b _ => by unfold g; split_ifs <;> positivity
    calc
      _ ≤ ∏ e : X, 2 * (if e ∈ s then Real.exp (t ^ 2 / 2) else 1) :=
        Finset.prod_le_prod₀ (fun e _ => hpos e) (fun e _ => by
          simpa only [Fintype.sum_bool, add_comm] using hg e)
      _ = _ := by
        have hf : Finset.univ.filter (· ∈ s) = s := by ext e; simp
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          ← Finset.prod_filter, hf, Finset.prod_const, ← Real.exp_nat_mul]
  have hsign (ω : X → Bool) : ∑ e ∈ s, sign ω e =
      (2 : ℝ) * ((s.filter (fun e => ω e = want e)).card : ℝ) - c := by
    simp only [sign, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    have h := Finset.card_filter_add_card_filter_not (s := s) (p := fun e => ω e = want e)
    have hc' : ((s.filter (fun e => ω e = want e)).card : ℝ) +
        ((s.filter (fun e => ω e ≠ want e)).card : ℝ) = c := by
      dsimp [c]
      exact_mod_cast h
    linarith only [hc']
  have hpoint (ω : X → Bool) :
      (if c / 2 + a < ((s.filter (fun e => ω e = want e)).card : ℝ) then (1 : ℝ) else 0)
          * Real.exp (t * (2 * a)) ≤ Real.exp (t * ∑ e ∈ s, sign ω e) := by
    split_ifs with h
    · rw [one_mul, Real.exp_le_exp, hsign]
      apply mul_le_mul_of_nonneg_left _ ht
      linarith only [h]
    · rw [zero_mul]
      positivity
  have hfactor : Real.exp (c * (t ^ 2 / 2)) =
      Real.exp (t * (2 * a)) * Real.exp (-(2 * a ^ 2 / c)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [t]
    field_simp [hc.ne'] <;> ring
  unfold boolProb boolExpect
  change (∑ ω : X → Bool, if c / 2 + a < ((s.filter (fun e => ω e = want e)).card : ℝ)
      then (1 : ℝ) else 0) / (2 : ℝ) ^ Fintype.card X ≤ Real.exp (-(2 * a ^ 2 / c))
  rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_left₀ (Real.exp_pos (t * (2 * a))),
    Finset.sum_mul]
  refine (Finset.sum_le_sum (fun ω _ => hpoint ω)).trans (hmoment.trans_eq ?_)
  rw [hfactor]
  ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
