import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart3a
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.RationalSourceSupport
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.CostGrid
import Lean.Util.CollectAxioms
import Mathlib.Analysis.Convex.StdSimplex

/-! A continuous violation function for the bounded nested-chain constraints. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

section
variable {k m B : ℕ} {X : Type} {Y : Fin k → Type}
variable [Fintype X] [∀ j, Fintype (Y j)]

local notation "Ω" => NestedParameterJoint (X := X) (Y := Y) m B
local notation "Param" => NestedParameter (X := X) (Y := Y) m B

/-- The compact real domain covered by simplex and cost grids. -/
def nestedParameterDomain (upper : ℝ) : Set Param :=
  stdSimplex ℝ Ω ×ˢ Set.Icc (fun _ => 0) (fun _ => upper)

theorem nestedParameterDomain_isCompact (upper : ℝ) :
    IsCompact (nestedParameterDomain (X := X) (Y := Y) (m := m) (B := B) upper) :=
  (isCompact_stdSimplex ℝ Ω).prod isCompact_Icc

/-- A positive integer that bounds every cumulative cost of a finite nested chain. -/
def nestedCostCap (X : Type) [Fintype X] (m : ℕ) : ℕ :=
  (m + 1) * (Fintype.card X + 1)

theorem nestedCostCap_pos (X : Type) [Fintype X] (m : ℕ) : 0 < nestedCostCap X m :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem sourceHX_mul_le_nestedCostCap (P : ProbDist (X × (∀ j : Fin k, Y j))) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * sourceHX P ≤ (nestedCostCap X m : ℝ) := by
  haveI : Nonempty X := probDist_nonempty P.fst
  have hH : sourceHX P ≤ (Fintype.card X : ℝ) :=
    (shannonEntropy_le_log2_card P.fst).trans (log2_nat_le_self _ Fintype.card_pos)
  push_cast [nestedCostCap]
  exact mul_le_mul_of_nonneg_left (hH.trans (by linarith)) (by positivity)

/-- Accumulated deviations from the marginal, Markov and rate constraints. -/
noncomputable def nestedParameterViolation (P : ProbDist (X × (∀ j : Fin k, Y j)))
    (qc : Param) : ℝ := by
  classical
  exact
    (∑ xy : X × (∀ j : Fin k, Y j), |(∑ t : Ω, if t.2 = xy then qc.1 t else 0) - P.pmf xy|) +
    |condEntropyFun (fun t : Ω => (t.1, t.2.1)) qc.1 -
      condEntropyFun (fun t : Ω => (t.1, (t.2.2, t.2.1))) qc.1| +
    (∑ s : Fin m,
      |condEntropyFun (fun t : Ω => (fun i : {i : Fin m // i.1 < s.1} => t.1 i.1, t.1 s)) qc.1 -
       condEntropyFun (fun t : Ω => (fun i : {i : Fin m // i.1 < s.1} => t.1 i.1,
         ((fun i : {i : Fin m // s.1 < i.1} => t.1 i.1, t.2.1), t.1 s))) qc.1|) +
    |qc.2 0| +
    (∑ s : Fin (m + 1),
      let δ := qc.2 s.succ - qc.2 s.castSucc
      let available := condEntropyFun (fun t : Ω => (t.2.1, stageValFlat s.castSucc t)) qc.1 -
        condEntropyFun (fun t : Ω => (t.2.1, (stageValFlat s.succ t, stageValFlat s.castSucc t))) qc.1
      max (-δ) 0 + max (δ - available) 0)

theorem nestedParameterViolation_continuous (P : ProbDist (X × (∀ j : Fin k, Y j))) :
    Continuous (nestedParameterViolation (m := m) (B := B) P) := by
  classical
  unfold nestedParameterViolation
  refine (((Continuous.add ?_ ?_).add ?_).add ?_).add ?_
  · refine continuous_finsetSum _ fun xy _ => Continuous.abs (Continuous.sub ?_ continuous_const)
    refine continuous_finsetSum _ fun t _ => ?_
    by_cases h : t.2 = xy
    · simp only [h, if_true]; exact (continuous_apply t).comp continuous_fst
    · simp only [h, if_false]; exact continuous_const
  · exact (((condEntropyFun_continuous _).sub (condEntropyFun_continuous _)).comp continuous_fst).abs
  · refine continuous_finsetSum (Finset.univ : Finset (Fin m)) fun s _ => ?_
    let f : Ω → _ := fun t => (fun i : {i : Fin m // i.1 < s.1} => t.1 i.1, t.1 s)
    let g : Ω → _ := fun t => (fun i : {i : Fin m // i.1 < s.1} => t.1 i.1,
      ((fun i : {i : Fin m // s.1 < i.1} => t.1 i.1, t.2.1), t.1 s))
    exact (((condEntropyFun_continuous f).sub (condEntropyFun_continuous g)).comp
      (continuous_fst : Continuous (Prod.fst : Param → (Ω → ℝ)))).abs
  · exact ((continuous_apply 0).comp continuous_snd).abs
  · change Continuous (fun qc : Param => ∑ s : Fin (m + 1),
      let δ := qc.2 s.succ - qc.2 s.castSucc
      let available := condEntropyFun (fun t : Ω => (t.2.1, stageValFlat s.castSucc t)) qc.1 -
        condEntropyFun (fun t : Ω => (t.2.1, (stageValFlat s.succ t, stageValFlat s.castSucc t))) qc.1
      max (-δ) 0 + max (δ - available) 0)
    refine continuous_finsetSum (Finset.univ : Finset (Fin (m + 1))) fun s _ => ?_
    have hDelta : Continuous (fun qc : Param => qc.2 s.succ - qc.2 s.castSucc) :=
      ((continuous_apply s.succ).comp continuous_snd).sub ((continuous_apply s.castSucc).comp continuous_snd)
    have hAvailable : Continuous (fun qc : Param =>
        condEntropyFun (fun t : Ω => (t.2.1, stageValFlat s.castSucc t)) qc.1 -
          condEntropyFun (fun t : Ω => (t.2.1, (stageValFlat s.succ t, stageValFlat s.castSucc t))) qc.1) :=
      ((condEntropyFun_continuous _).sub (condEntropyFun_continuous _)).comp continuous_fst
    exact (hDelta.neg.max continuous_const).add ((hDelta.sub hAvailable).max continuous_const)

private theorem nonneg_sum_le_zero_iff {I : Type*} [Fintype I] (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) ≤ 0 ↔ ∀ i, f i ≤ 0 := by
  refine ⟨fun h i => (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)).trans h, ?_⟩
  intro h
  exact Finset.sum_nonpos fun i _ => h i

private theorem add_nonneg_le_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b ≤ 0 ↔ a ≤ 0 ∧ b ≤ 0 := by
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1, h.2]⟩

/-- The compact domain and zero constraint violation characterize exactly the feasible parameters. -/
theorem nestedParameterFeasible_iff (P : ProbDist (X × (∀ j : Fin k, Y j))) (upper : ℝ)
    {qc : Param} :
    qc ∈ nestedParameterFeasible P m B upper ↔
      qc ∈ nestedParameterDomain upper ∧ nestedParameterViolation P qc ≤ 0 := by
  classical
  have violation_iff (a b : ℝ) : max (-a) 0 + max (a - b) 0 ≤ 0 ↔ 0 ≤ a ∧ a ≤ b := by
    rw [add_nonneg_le_zero_iff (le_max_right _ _) (le_max_right _ _), max_le_iff, max_le_iff]
    simp
  have violation_sum (s : Fin (m + 1)) :
      0 ≤ (let δ := qc.2 s.succ - qc.2 s.castSucc
           let available := condEntropyFun (fun t : Ω => (t.2.1, stageValFlat s.castSucc t)) qc.1 -
             condEntropyFun (fun t : Ω => (t.2.1, (stageValFlat s.succ t, stageValFlat s.castSucc t))) qc.1
           max (-δ) 0 + max (δ - available) 0) :=
    add_nonneg (le_max_right _ _) (le_max_right _ _)
  unfold nestedParameterViolation
  rw [add_nonneg_le_zero_iff (by positivity) (Finset.sum_nonneg fun s _ => violation_sum s),
    add_nonneg_le_zero_iff (by positivity) (abs_nonneg _),
    add_nonneg_le_zero_iff (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    add_nonneg_le_zero_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)]
  simp only [nonneg_sum_le_zero_iff _ (fun _ => abs_nonneg _), nonneg_sum_le_zero_iff _ violation_sum,
    abs_nonpos_iff, sub_eq_zero, violation_iff]
  unfold nestedParameterFeasible nestedParameterDomain
  constructor
  · rintro ⟨⟨⟨hnonneg, _⟩, hCost⟩, hMass, hMarg, hMY, hMS, hc0, hStep⟩
    exact ⟨⟨⟨hnonneg, hMass⟩, hCost⟩, ⟨⟨⟨⟨hMarg, sub_eq_zero.mp hMY⟩,
      fun s => sub_eq_zero.mp (hMS s)⟩, hc0⟩, hStep⟩⟩
  · rintro ⟨⟨⟨hnonneg, hMass⟩, hCost⟩, ⟨⟨⟨⟨hMarg, hMY⟩, hMS⟩, hc0⟩, hStep⟩⟩
    have hle (t : Ω) : qc.1 t ≤ 1 :=
      (Finset.single_le_sum (fun z _ => hnonneg z) (Finset.mem_univ t)).trans_eq hMass
    exact ⟨⟨⟨hnonneg, hle⟩, hCost⟩, hMass, hMarg, sub_eq_zero.mpr hMY,
      fun s => sub_eq_zero.mpr (hMS s), hc0, hStep⟩

variable [DecidableEq X] [∀ j, DecidableEq (Y j)]

/-- Evaluate the feasibility residual with rational marginal sums and entropy estimates. -/
def rationalNestedViolation (p : X × (∀ j : Fin k, Y j) → ℚ) (q : Ω → ℚ)
    (c : Fin (m + 2) → ℚ) (t : ℚ) : ℚ :=
  (∑ xy, |(∑ u : Ω, if u.2 = xy then q u else 0) - p xy|) +
  |rationalMappedCondEntropyAt q (fun u : Ω => (u.1, u.2.1)) t -
    rationalMappedCondEntropyAt q (fun u : Ω => (u.1, (u.2.2, u.2.1))) t| +
  (∑ s : Fin m,
    |rationalMappedCondEntropyAt q
        (fun u : Ω => (fun i : {i : Fin m // i.1 < s.1} => u.1 i.1, u.1 s)) t -
     rationalMappedCondEntropyAt q
        (fun u : Ω => (fun i : {i : Fin m // i.1 < s.1} => u.1 i.1,
          ((fun i : {i : Fin m // s.1 < i.1} => u.1 i.1, u.2.1), u.1 s))) t|) +
  |c 0| +
  (∑ s : Fin (m + 1),
    let δ := c s.succ - c s.castSucc
    let available := rationalMappedCondEntropyAt q (fun u : Ω => (u.2.1, stageValFlat s.castSucc u)) t -
      rationalMappedCondEntropyAt q
        (fun u : Ω => (u.2.1, (stageValFlat s.succ u, stageValFlat s.castSucc u))) t
    max (-δ) 0 + max (δ - available) 0)

private theorem add_error {a b c d u v : ℝ} (ha : |a - b| ≤ u) (hb : |c - d| ≤ v) :
    |a + c - (b + d)| ≤ u + v := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

private theorem sub_error {a b c d u v : ℝ} (ha : |a - b| ≤ u) (hb : |c - d| ≤ v) :
    |a - c - (b - d)| ≤ u + v := by
  rw [sub_sub_sub_comm, sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add ha (by rwa [abs_neg]))

private theorem sum_error_of_bound {I : Type*} [Fintype I] {a b v : I → ℝ}
    (h : ∀ i, |a i - b i| ≤ v i) :
    |(∑ i, a i) - ∑ i, b i| ≤ ∑ i, v i := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)

private theorem sum_error {I : Type*} [Fintype I] {a b : I → ℝ} {v : ℝ}
    (h : ∀ i, |a i - b i| ≤ v) :
    |(∑ i, a i) - ∑ i, b i| ≤ (Fintype.card I : ℝ) * v := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using sum_error_of_bound h

private def condSlope {A D : Type} [Fintype A] [Fintype D] (_ : Ω → A × D) : ℕ :=
  4 * (Fintype.card (A × D) + Fintype.card D)

/-- A computable continuity coefficient for the violation, for squared mass radius and linear cost radius. -/
def nestedViolationSlope : ℕ :=
  Fintype.card (X × (∀ j : Fin k, Y j)) + 1 +
  (condSlope (fun u : Ω => (u.1, u.2.1)) +
    condSlope (fun u : Ω => (u.1, (u.2.2, u.2.1)))) +
  (∑ s : Fin m,
    (condSlope (fun u : Ω => (fun i : {i : Fin m // i.1 < s.1} => u.1 i.1, u.1 s)) +
      condSlope (fun u : Ω => (fun i : {i : Fin m // i.1 < s.1} => u.1 i.1,
        ((fun i : {i : Fin m // s.1 < i.1} => u.1 i.1, u.2.1), u.1 s))))) +
  (∑ s : Fin (m + 1),
    (4 + condSlope (fun u : Ω => (u.2.1, stageValFlat s.castSucc u)) +
      condSlope (fun u : Ω => (u.2.1, (stageValFlat s.succ u, stageValFlat s.castSucc u)))))

private theorem sum_ite_eq_map_pmf {A D : Type} [Fintype A] [Fintype D] [DecidableEq D]
    (Q : ProbDist A) (f : A → D) (d : D) :
    (∑ a, if f a = d then Q.pmf a else 0) = (Q.map f).pmf d := by
  classical
  unfold ProbDist.map
  exact Finset.sum_congr rfl fun a _ => by
    by_cases h : f a = d <;> simp [h]

set_option maxHeartbeats 1800000 in
theorem nestedParameterViolation_grid_modulus (P : ProbDist (X × (∀ j : Fin k, Y j)))
    (Q R : ProbDist Ω) (a b : Fin (m + 2) → ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hQR : 2 * tvDistance Q R ≤ t * t) (hc : ∀ s, |a s - b s| ≤ t) :
    |nestedParameterViolation P (Q.pmf, a) - nestedParameterViolation P (R.pmf, b)| ≤
      (nestedViolationSlope (X := X) (Y := Y) (m := m) (B := B) : ℝ) * t := by
  classical
  have hE {A D : Type} [Fintype A] [Fintype D] (f : Ω → A × D) :
      |condEntropy (Q.map f) - condEntropy (R.map f)| ≤ (condSlope f : ℝ) * t := by
    simpa only [condSlope, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
      condEntropy_grid_modulus f Q R ht hQR
  have hMarg (xy : X × (∀ j : Fin k, Y j)) :
      |(∑ u : Ω, if u.2 = xy then Q.pmf u else 0) - ∑ u : Ω, if u.2 = xy then R.pmf u else 0| ≤ t := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ u : Ω, |Q.pmf u - R.pmf u| := Finset.sum_le_sum fun u _ => by
        by_cases h : u.2 = xy <;> simp [h]
      _ ≤ t * t := by unfold tvDistance at hQR; linarith
      _ ≤ t := by nlinarith [mul_le_mul_of_nonneg_left ht1 ht.le]
  have hSteps (s : Fin m) :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans
      (sub_error (hE (fun u : Ω => (fun i : {i : Fin m // i.1 < s.1} => u.1 i.1, u.1 s)))
        (hE (fun u : Ω => (fun i : {i : Fin m // i.1 < s.1} => u.1 i.1,
          ((fun i : {i : Fin m // s.1 < i.1} => u.1 i.1, u.2.1), u.1 s)))))
  have hCost (s : Fin (m + 1)) :=
    sub_error (hc s.succ) (hc s.castSucc)
  have hAvailable (s : Fin (m + 1)) :=
    sub_error (hE (fun u : Ω => (u.2.1, stageValFlat s.castSucc u)))
      (hE (fun u : Ω => (u.2.1, (stageValFlat s.succ u, stageValFlat s.castSucc u))))
  have hMarginal (xy : X × (∀ j : Fin k, Y j)) :
      |(|(Q.map Prod.snd).pmf xy - P.pmf xy| -
        |(R.map Prod.snd).pmf xy - P.pmf xy|)| ≤ t := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    simpa only [sum_ite_eq_map_pmf] using hMarg xy
  have hMarkov :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans
      (sub_error (hE (fun u : Ω => (u.1, u.2.1))) (hE (fun u : Ω => (u.1, (u.2.2, u.2.1)))))
  have hRateFirst (s : Fin (m + 1)) :
      |max (-(a s.succ - a s.castSucc)) 0 - max (-(b s.succ - b s.castSucc)) 0| ≤ t + t := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [neg_sub_neg, abs_sub_comm]
    exact hCost s
  have hRateSecond (s : Fin (m + 1)) :=
    (abs_max_sub_max_le_abs _ _ 0).trans (sub_error (hCost s) (hAvailable s))
  have hRate (s : Fin (m + 1)) := add_error (hRateFirst s) (hRateSecond s)
  have hOrigin := (abs_abs_sub_abs_le_abs_sub (a 0) (b 0)).trans (hc 0)
  have hTotal := add_error
    (add_error (add_error (add_error (sum_error hMarginal) hMarkov) (sum_error_of_bound hSteps)) hOrigin)
    (sum_error_of_bound hRate)
  simp only [nestedParameterViolation, condEntropyFun_eq_condEntropy, sum_ite_eq_map_pmf]
  refine hTotal.trans_eq ?_
  simp only [nestedViolationSlope, Nat.cast_add, Nat.cast_sum, Nat.cast_one,
    Finset.sum_mul, Finset.sum_add_distrib, add_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

set_option maxHeartbeats 1800000 in
theorem rationalNestedViolation_error (P : ProbDist (X × (∀ j : Fin k, Y j))) (Q : ProbDist Ω)
    {p : X × (∀ j : Fin k, Y j) → ℚ} {q : Ω → ℚ}
    (hp : ∀ xy, (p xy : ℝ) = P.pmf xy) (hq : ∀ u, (q u : ℝ) = Q.pmf u)
    (c : Fin (m + 2) → ℚ) {t : ℚ} (ht : 0 < t) :
    |(rationalNestedViolation p q c t : ℝ) -
      nestedParameterViolation P (Q.pmf, fun s => (c s : ℝ))|
      ≤ 4 * ((m : ℝ) + 1) * (t : ℝ) := by
  classical
  have hE {A D : Type} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D] (f : Ω → A × D) :
      |(rationalMappedCondEntropyAt q f t : ℝ) - condEntropy (Q.map f)| ≤ (t : ℝ) :=
    rationalMappedCondEntropyAt_error Q hq f ht
  have hmarg (xy : X × (∀ j : Fin k, Y j)) :
      ((∑ u : Ω, if u.2 = xy then q u else 0 : ℚ) : ℝ) =
        ∑ u : Ω, if u.2 = xy then Q.pmf u else 0 := by
    simp only [Rat.cast_sum]
    exact Finset.sum_congr rfl fun u _ => by
      by_cases h : u.2 = xy <;> simp [h, hq]
  have hmain : |(rationalMappedCondEntropyAt q (fun u : Ω => (u.1, u.2.1)) t : ℝ) -
      (rationalMappedCondEntropyAt q (fun u : Ω => (u.1, (u.2.2, u.2.1))) t : ℝ) -
      (condEntropy (Q.map (fun u : Ω => (u.1, u.2.1))) -
        condEntropy (Q.map (fun u : Ω => (u.1, (u.2.2, u.2.1)))))| ≤ 2 * (t : ℝ) := by
    simpa [two_mul] using sub_error (hE (fun u : Ω => (u.1, u.2.1)))
      (hE (fun u : Ω => (u.1, (u.2.2, u.2.1))))
  have hMarginal :
      |(∑ xy : X × (∀ j : Fin k, Y j), |(Q.map Prod.snd).pmf xy - P.pmf xy|) -
        (∑ xy : X × (∀ j : Fin k, Y j), |(Q.map Prod.snd).pmf xy - P.pmf xy|)| ≤ 0 := by
    simp
  have hMarkov := (abs_abs_sub_abs_le_abs_sub _ _).trans hmain
  have hStep (s : Fin m) :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans
      (sub_error (hE (fun u : Ω => (fun i : {i : Fin m // i.1 < s.1} => u.1 i.1, u.1 s)))
        (hE (fun u : Ω => (fun i : {i : Fin m // i.1 < s.1} => u.1 i.1,
          ((fun i : {i : Fin m // s.1 < i.1} => u.1 i.1, u.2.1), u.1 s)))))
  have hCostZero : |(|(c 0 : ℝ)| - |(c 0 : ℝ)|)| ≤ 0 := by simp
  have hRate (s : Fin (m + 1)) :
      let δ := (c s.succ : ℝ) - (c s.castSucc : ℝ)
      let A := (rationalMappedCondEntropyAt q (fun u : Ω => (u.2.1, stageValFlat s.castSucc u)) t : ℝ) -
        (rationalMappedCondEntropyAt q (fun u : Ω => (u.2.1, (stageValFlat s.succ u, stageValFlat s.castSucc u))) t : ℝ)
      let B := condEntropy (Q.map (fun u : Ω => (u.2.1, stageValFlat s.castSucc u))) -
        condEntropy (Q.map (fun u : Ω => (u.2.1, (stageValFlat s.succ u, stageValFlat s.castSucc u))))
      |(max (-δ) 0 + max (δ - A) 0) - (max (-δ) 0 + max (δ - B) 0)| ≤ 2 * (t : ℝ) := by
    dsimp only
    rw [add_sub_add_left_eq_sub]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    simpa [two_mul] using sub_error
      (hE (fun u : Ω => (u.2.1, stageValFlat s.castSucc u)))
      (hE (fun u : Ω => (u.2.1, (stageValFlat s.succ u, stageValFlat s.castSucc u))))
  have hTotal := add_error
    (add_error (add_error (add_error hMarginal hMarkov) (sum_error hStep)) hCostZero)
    (sum_error hRate)
  simp only [rationalNestedViolation, nestedParameterViolation, Rat.cast_add, Rat.cast_sum,
    Rat.cast_sub, Rat.cast_abs, Rat.cast_max, Rat.cast_neg, Rat.cast_zero, hp, hmarg,
    condEntropyFun_eq_condEntropy, sum_ite_eq_map_pmf]
  refine hTotal.trans_eq ?_
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  ring


end

open Lean in
run_cmd do
  for result in #[``nestedParameterDomain_isCompact, ``nestedParameterViolation_continuous,
      ``nestedParameterFeasible_iff, ``rationalNestedViolation_error, ``sourceHX_mul_le_nestedCostCap,
      ``nestedParameterViolation_grid_modulus] do
    let axioms ← collectAxioms result
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {result}: {axioms}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
