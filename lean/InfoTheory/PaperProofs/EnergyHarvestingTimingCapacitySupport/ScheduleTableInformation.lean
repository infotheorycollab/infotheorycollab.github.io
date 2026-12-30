import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CountableScheduleTable

/-! A nonnegative Bregman-series representation of mutual information for
countable weighted output rows. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The mass of one weighted row is bounded by the sum of the rows. -/
lemma weightedOutput_le {a w : ℕ → ℝ} (ha : Summable a) (ha0 : ∀ u, 0 ≤ a u)
    (hw0 : ∀ u, 0 ≤ w u) (hw1 : ∀ u, w u ≤ 1) (u : ℕ) :
    a u * w u ≤ ∑' v, a v * w v :=
  (ha.of_nonneg_of_le (fun v => mul_nonneg (ha0 v) (hw0 v))
    (fun v => mul_le_of_le_one_right (ha0 v) (hw1 v))).le_tsum u
    (fun v _ => mul_nonneg (ha0 v) (hw0 v))

private lemma negMulLog_le_one {w : ℝ} (hw : 0 ≤ w) : negMulLog w ≤ 1 := by
  by_cases h : w = 0
  · simp [h, negMulLog_zero]
  have hb := bregman_nonneg hw (show (0 : ℝ) < 1 from zero_lt_one)
  rw [bregman, ite_eq_right h, div_one] at hb
  unfold negMulLog
  linarith

private lemma weightedBregman_expand {a w p : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hwp : a * w ≤ p) :
    a * bregman w p = a * p - (a * w) * (1 + Real.log p) - a * negMulLog w := by
  by_cases ha' : a = 0
  · simp [ha']
  by_cases hw' : w = 0
  · simp [hw', bregman, negMulLog_zero]
  have hp' : 0 < p := (mul_pos (lt_of_le_of_ne ha (Ne.symm ha'))
    (lt_of_le_of_ne hw (Ne.symm hw'))).trans_le hwp
  rw [bregman, ite_eq_right hw', Real.log_div hw' hp'.ne', negMulLog]
  ring

/-- At a fixed output, averaging the Bregman contributions is the entropy
of the output mass minus the average conditional entropy contribution. -/
lemma weightedBregman_column {a w : ℕ → ℝ} (ha : HasSum a 1) (ha0 : ∀ u, 0 ≤ a u)
    (hw0 : ∀ u, 0 ≤ w u) (hw1 : ∀ u, w u ≤ 1) :
    let p := ∑' u, a u * w u
    HasSum (fun u => a u * bregman (w u) p)
        (negMulLog p - ∑' u, a u * negMulLog (w u)) ∧
      ∀ u, 0 ≤ a u * bregman (w u) p := by
  let p := ∑' u, a u * w u
  have hw : Summable (fun u => a u * w u) := ha.summable.of_nonneg_of_le
    (fun u => mul_nonneg (ha0 u) (hw0 u)) (fun u => mul_le_of_le_one_right (ha0 u) (hw1 u))
  have hp : 0 ≤ p := tsum_nonneg (fun u => mul_nonneg (ha0 u) (hw0 u))
  have hd : Summable (fun u => a u * negMulLog (w u)) := ha.summable.of_nonneg_of_le
    (fun u => mul_nonneg (ha0 u) (negMulLog_nonneg (hw0 u) (hw1 u)))
    (fun u => mul_le_of_le_one_right (ha0 u) (negMulLog_le_one (hw0 u)))
  have hle := weightedOutput_le ha.summable ha0 hw0 hw1
  constructor
  · have hs := ((ha.mul_right p).sub (hw.hasSum.mul_right (1 + Real.log p))).sub hd.hasSum
    rw [one_mul, show p - p * (1 + Real.log p) = negMulLog p by unfold negMulLog; ring] at hs
    exact hs.congr_fun (fun u => weightedBregman_expand (ha0 u) (hw0 u) (hle u))
  · intro u
    rcases hp.eq_or_lt with hz | hp'
    · have hzero : a u * w u = 0 := le_antisymm ((hle u).trans_eq hz.symm)
        (mul_nonneg (ha0 u) (hw0 u))
      rcases mul_eq_zero.mp hzero with hua | huw
      · rw [hua, zero_mul]
      · simpa only [huw, bregman, ↓reduceIte, sub_zero, zero_add] using mul_nonneg (ha0 u) hp
    · exact mul_nonneg (ha0 u) (bregman_nonneg (hw0 u) hp')

/-- For a countable matrix of conditional masses, finite marginal entropy
suffices to sum the nonnegative Bregman and conditional-entropy series. -/
lemma weightedBregman_series {a : ℕ → ℝ} {w : ℕ → ℕ → ℝ} (ha : HasSum a 1)
    (ha0 : ∀ u, 0 ≤ a u) (hw0 : ∀ u t, 0 ≤ w u t) (hw1 : ∀ u t, w u t ≤ 1)
    (hm : Summable (fun t => negMulLog (∑' u, a u * w u t))) :
    let p (t : ℕ) := ∑' u, a u * w u t
    HasSum (fun v : ℕ × ℕ => a v.1 * bregman (w v.1 v.2) (p v.2))
        ((∑' t, negMulLog (p t)) - ∑' u, a u * ∑' t, negMulLog (w u t)) ∧
      (∀ v : ℕ × ℕ, 0 ≤ a v.1 * bregman (w v.1 v.2) (p v.2)) ∧
      (∑' t, ∑' u, a u * negMulLog (w u t)) = ∑' u, a u * ∑' t, negMulLog (w u t) := by
  let p (t : ℕ) := ∑' u, a u * w u t
  let c (t u : ℕ) := a u * negMulLog (w u t)
  let b (t u : ℕ) := a u * bregman (w u t) (p t)
  have hcol (t : ℕ) : HasSum (b t) (negMulLog (p t) - ∑' u, c t u) ∧ ∀ u, 0 ≤ b t u :=
    weightedBregman_column ha ha0 (fun u => hw0 u t) (fun u => hw1 u t)
  have hc0 (t u : ℕ) : 0 ≤ c t u := mul_nonneg (ha0 u) (negMulLog_nonneg (hw0 u t) (hw1 u t))
  have hcl (t : ℕ) : (∑' u, c t u) ≤ negMulLog (p t) := by
    have h : 0 ≤ ∑' u, b t u := tsum_nonneg ((hcol t).2)
    rw [(hcol t).1.tsum_eq] at h
    exact sub_nonneg.mp h
  have hcs : Summable (fun t => ∑' u, c t u) := hm.of_nonneg_of_le
    (fun t => tsum_nonneg (hc0 t)) hcl
  have hc : Summable (fun v : ℕ × ℕ => c v.1 v.2) :=
    (summable_prod_of_nonneg (fun v => hc0 v.1 v.2)).2
      ⟨fun t => ha.summable.of_nonneg_of_le (hc0 t)
         (fun u => mul_le_of_le_one_right (ha0 u) (negMulLog_le_one (hw0 u t))), hcs⟩
  have hb : Summable (fun v : ℕ × ℕ => b v.1 v.2) :=
    (summable_prod_of_nonneg (fun v => (hcol v.1).2 v.2)).2
      ⟨fun t => (hcol t).1.summable, by simpa only [(hcol _).1.tsum_eq] using hm.sub hcs⟩
  have hcEq : (∑' t, ∑' u, c t u) = ∑' u, a u * ∑' t, negMulLog (w u t) := by
    calc
      _ = ∑' u, ∑' t, c t u := hc.tsum_comm.symm
      _ = _ := by simp_rw [c, tsum_mul_left]
  refine ⟨?_, fun v => (hcol v.2).2 v.1, hcEq⟩
  have hEq : (∑' v : ℕ × ℕ, b v.2 v.1) =
      (∑' t, negMulLog (p t)) - ∑' u, a u * ∑' t, negMulLog (w u t) := by
    calc
      _ = ∑' v : ℕ × ℕ, b v.1 v.2 := Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) _
      _ = ∑' t, ∑' u, b t u := hb.tsum_prod' (fun t => (hcol t).1.summable)
      _ = _ := by
        simp_rw [(hcol _).1.tsum_eq]
        rw [hm.tsum_sub hcs, hcEq]
  exact hEq ▸ hb.prod_symm.hasSum

/-- The weighted Bregman series of the rows of a causal strategy sums to
its mutual information. -/
theorem DiscreteStrategy.hasSum_weightedBregman {q : ℝ} (D : DiscreteStrategy q)
    (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun v : ℕ × ℕ => D.prob v.1 * bregman (D.condOut v.1 v.2) (D.outP v.2))
        D.mutualInfo ∧
      ∀ v : ℕ × ℕ, 0 ≤ D.prob v.1 * bregman (D.condOut v.1 v.2) (D.outP v.2) := by
  let F := D.refinementFlow hq0 hq1
  have hm : Summable (fun t => negMulLog (D.outP t)) := by
    simpa only [DAGFlow.toDistN, F, D.refinementFlow_outP hq0 hq1] using
      (F.toDistN hq0 hq1).summable_entropy (D.refinementFlow_finiteMean hq0 hq1)
  have hs := weightedBregman_series D.prob_hasSum D.prob_nonneg
    (fun u t => (D.conditionalDist hq0 hq1 u).nonneg t)
    (fun u t => (D.conditionalDist hq0 hq1 u).le_one t) hm
  exact ⟨hs.1, hs.2.1⟩

/-- Each path has at most one incoming edge at a given output time. -/
lemma Continuation.pathFlow_condEnt_column (C : Continuation 0) (q : ℝ) (t : ℕ) :
    (∑ i ∈ Finset.range t, (C.pathFlow q).pi i t * negMulLog (edgeWeight q i t)) =
      negMulLog ((C.pathFlow q).outP t) := by
  classical
  by_cases h : ∃ k, C.s (k + 1) = t
  · obtain ⟨k, rfl⟩ := h
    have hcol (A : ℕ → ℝ) :
        (∑ i ∈ Finset.range (C.s (k + 1)), (C.pathFlow q).pi i (C.s (k + 1)) * A i) =
          A (C.s k) := by
      rw [Finset.sum_eq_single (C.s k)]
      · simp only [Continuation.pathFlow, if_pos (show ∃ l, C.s l = C.s k ∧
          C.s (l + 1) = C.s (k + 1) from ⟨k, rfl, rfl⟩), one_mul]
      · intro i _ hi
        have hp : ¬∃ l, C.s l = i ∧ C.s (l + 1) = C.s (k + 1) := by
          rintro ⟨l, hli, hlk⟩
          have heq := C.strictMono.injective hlk
          have : l = k := by omega
          subst l
          exact hi hli.symm
        simp [Continuation.pathFlow, hp]
      · exact fun hk => False.elim (hk (Finset.mem_range.mpr (C.strictMono (Nat.lt_succ_self k))))
    rw [hcol, DAGFlow.outP, hcol]
  · have hzero (i : ℕ) : (C.pathFlow q).pi i t = 0 := by
      exact if_neg (fun ⟨k, _, hk⟩ => h ⟨k, hk⟩)
    simp [DAGFlow.outP, hzero, negMulLog_zero]

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``weightedBregman_column, ``weightedBregman_series, ``DiscreteStrategy.hasSum_weightedBregman,
      ``Continuation.pathFlow_condEnt_column] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
