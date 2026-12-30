import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.AffinityBudget

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel
variable (q : ℝ) (hq : 0 < q) (hq' : q < 1)
include hq hq'

noncomputable def peak (m : ℕ) :=
  sSup {r : ℝ | ∃ u v : Fin m → Bool, u ≠ v ∧ r = affinity q hq hq' u v}

theorem peak_attained {m : ℕ} (hm : 0 < m) :
    ∃ u v : Fin m → Bool, u ≠ v ∧ peak q hq hq' m = affinity q hq hq' u v ∧
      ∀ a b : Fin m → Bool, a ≠ b → affinity q hq hq' a b ≤ peak q hq hq' m := by
  obtain ⟨u,v,hne,hmx⟩ := affinity_max q hq hq' hm
  have h : peak q hq hq' m = affinity q hq hq' u v := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨u,v,hne,rfl⟩,?_⟩
    rintro _ ⟨a,b,hab,rfl⟩
    exact hmx a b hab
  exact ⟨u,v,hne,h,fun a b hab => (hmx a b hab).trans_eq h.symm⟩

private theorem prefix_erasure (a : Bool) (x y : List Bool) :
    q * deletionProb q x y ≤ deletionProb q (a :: x) y := by
  have hr := sub_pos.mpr hq'
  have hnon (u v : List Bool) : 0 ≤ deletionProb q u v := by
    unfold deletionProb
    split <;> positivity
  by_cases h : y.length ≤ x.length
  · have hc : subseqCount x y ≤ subseqCount (a::x) y := by
      cases y with
      | nil => cases x <;> simp [subseqCount]
      | cons b y => rw [subseqCount]; omega
    rw [deletionProb, deletionProb, List.length_cons, ite_eq_left h, ite_eq_left (by omega),
      Nat.succ_sub h, pow_succ]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : (subseqCount x y:ℝ) ≤ _)
        (pow_nonneg hr.le y.length)) (pow_nonneg hq.le (x.length-y.length+1))
    rw [pow_succ] at hh
    linarith
  · rw [deletionProb, ite_eq_right h, mul_zero]
    exact hnon _ _

theorem peak_range {m : ℕ} (hm : 0 < m) : q ≤ peak q hq hq' m ∧ peak q hq hq' m < 1 := by
  obtain ⟨a,b,hab,he,hmax⟩ := peak_attained q hq hq' hm
  refine ⟨?_, he.trans_lt (affinity_bounds q hq hq' hab).2⟩
  cases m with
  | zero => omega
  | succ m =>
    let x (_ : Fin m) := false
    let u : Fin (m+1) → Bool := Fin.cons false x
    let v : Fin (m+1) → Bool := Fin.cons true x
    have hn : u ≠ v := fun h => Bool.false_ne_true (by simpa [u,v] using congrFun h 0)
    refine le_trans ?_ (hmax u v hn)
    have hs := deletionProb_sum_one q (List.ofFn x) (m+1) (by simp)
    calc
      q = ∑ y : Trace (m+1), q * deletionProb q (List.ofFn x) (List.ofFn y.2) := by
        rw [← Finset.mul_sum, hs, mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y _
        let W := deletionDMC q hq.le hq'.le (m+1)
        let z := q * deletionProb q (List.ofFn x) (List.ofFn y.2)
        have hu : z ≤ W.trans u y := by
          change z ≤ deletionProb q (List.ofFn (Fin.cons false x)) _
          rw [List.ofFn_cons]
          exact prefix_erasure q hq hq' _ _ _
        have hv : z ≤ W.trans v y := by
          change z ≤ deletionProb q (List.ofFn (Fin.cons true x)) _
          rw [List.ofFn_cons]
          exact prefix_erasure q hq hq' _ _ _
        have hz : 0 ≤ z := mul_nonneg hq.le (by
          have hr := sub_pos.mpr hq'
          unfold deletionProb
          split <;> positivity)
        exact (Real.sqrt_sq hz).symm.le.trans
          (Real.sqrt_le_sqrt ((sq z).le.trans (mul_le_mul hu hv hz (W.nonneg _ _))))

noncomputable def budgetBound (ε : ℝ) (m : ℕ) :=
  Real.log (1 / (2 * 2 ^ m * (m:ℝ) * Real.log 2 * ε)) /
    (2 * Real.log (1 / peak q hq hq' m))

theorem budgetBound_le {ε : ℝ} (he : 0 < ε) {T : ℕ} (hF : Feasible q hq.le hq'.le ε T)
    {m : ℕ} (hm : 0 < m) : budgetBound q hq hq' ε m ≤ T := by
  obtain ⟨u,v,hne,h,_⟩ := peak_attained q hq hq' hm
  rw [budgetBound, h]
  exact affinity_budget q hq hq' he hm hF hne

/-- The optimization is a maximum even when every displayed logarithmic
bound is negative. A one-symbol perturbation keeps the peak at least q. -/
theorem budgetBound_max {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → budgetBound q hq hq' ε n ≤ budgetBound q hq hq' ε m := by
  let f := budgetBound q hq hq' ε
  let d := 2 * Real.log (1/q)
  let B := |f 1| * d
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp B / (2 * Real.log 2 * ε))
  have htail (n : ℕ) (hn : N < n) : f n ≤ f 1 := by
    have hn' : 0 < n := by omega
    have hc := hN.trans (Nat.cast_lt.mpr hn)
    have hex : Real.exp B < 2 * 2 ^ n * (n:ℝ) * Real.log 2 * ε := by
      apply lt_of_lt_of_le ((div_lt_iff₀ (by positivity)).mp hc)
      calc
        _ = 2 * 1 * (n:ℝ) * Real.log 2 * ε := by ring
        _ ≤ _ := by gcongr; exact one_le_pow₀ (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos _) hex
    rw [Real.log_exp] at hlog
    obtain ⟨hlo,hhi⟩ := peak_range q hq hq' hn'
    let r := peak q hq hq' n
    have hr : 0 < r := hq.trans_le hlo
    have hd : 0 < 2 * Real.log (1/r) := mul_pos (by norm_num)
      (Real.log_pos ((one_lt_div hr).mpr hhi))
    have hd' : 2 * Real.log (1/r) ≤ d :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (one_div_le_one_div_of_le hq hlo)) (by norm_num)
    have hb : -(f 1 * (2 * Real.log (1/r))) ≤ B := by
      rw [← neg_mul]
      exact mul_le_mul (neg_le_abs _) hd' hd.le (abs_nonneg _)
    change Real.log (1 / (2 * 2 ^ n * (n:ℝ) * Real.log 2 * ε)) /
      (2 * Real.log (1/r)) ≤ f 1
    rw [div_le_iff₀ hd, one_div, Real.log_inv]
    linarith
  have h1 : 1 ∈ Finset.Icc 1 (N+1) := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image _ f ⟨1,h1⟩
  refine ⟨m,(Finset.mem_Icc.mp hm).1, fun n hn => ?_⟩
  by_cases h : N < n
  · exact (htail n h).trans (hmax 1 h1)
  · exact hmax n (Finset.mem_Icc.mpr ⟨hn,by omega⟩)

/-- Theorem 2(a), for any least feasible trace count. -/
theorem minimum_budget_bound {ε : ℝ} (he : 0 < ε) {T : ℕ}
    (ht : IsLeast {t | Feasible q hq.le hq'.le ε t} T) :
    ∃ m : ℕ, 0 < m ∧ (∀ n : ℕ, 0 < n → budgetBound q hq hq' ε n ≤ budgetBound q hq hq' ε m) ∧
      budgetBound q hq hq' ε m ≤ T := by
  obtain ⟨m,hm,hmax⟩ := budgetBound_max q hq hq' he
  exact ⟨m,hm,hmax,budgetBound_le q hq hq' he ht.1 hm⟩

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``peak_attained, ``peak_range, ``budgetBound_le, ``budgetBound_max,
      ``minimum_budget_bound] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
