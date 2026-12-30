import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.SignRank

/-! The truth-table rank reduction and the exact-rank case of Corollary 1. -/

open Finset
open scoped RealInnerProductSpace Classical

namespace InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank

/-- The real matrix with entries `0` and `1` given by the Boolean truth table. -/
def truthTable {X : Type*} {n : ℕ} (f : X → Word n → ZMod 2) : X → Word n → ℝ :=
  fun x y => if f x y = 0 then 0 else 1

/-- The sign row space has dimension at most `rank(M_f) + 1`, since `S = J - 2M_f`. -/
theorem signMatrix_rank_le_truthTable_rank_add_one {X : Type*} {n : ℕ}
    (f : X → Word n → ZMod 2) :
    matrixRank (fun x y => binarySign (f x y)) ≤ matrixRank (truthTable f) + 1 := by
  let T := matrixRowSpan (truthTable f)
  let U : Submodule ℝ (Rows (Word n)) := Submodule.span ℝ {rowOne}
  have hsub : matrixRowSpan (fun x y => binarySign (f x y)) ≤ T ⊔ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    have hrow : (WithLp.toLp 2 fun y => binarySign (f x y)) =
        rowOne - (2 : ℝ) • WithLp.toLp 2 (truthTable f x) := by
      ext y
      by_cases h : f x y = 0 <;> simp [binarySign, truthTable, rowOne, h] <;> norm_num
    change (WithLp.toLp 2 fun y => binarySign (f x y)) ∈ T ⊔ U
    rw [hrow]
    have hOne : rowOne ∈ U := Submodule.subset_span (Set.mem_singleton _)
    have hTruth : WithLp.toLp 2 (truthTable f x) ∈ T := Submodule.subset_span ⟨x, rfl⟩
    exact (T ⊔ U).sub_mem (Submodule.mem_sup_right hOne)
      ((T ⊔ U).smul_mem 2 (Submodule.mem_sup_left hTruth))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq T U
  have hU : Module.finrank ℝ U ≤ 1 :=
    finrank_span_le_card ({rowOne} : Set (Rows (Word n)))
  have hTU : Module.finrank ℝ ↥(T ⊔ U) ≤ Module.finrank ℝ T + 1 := by omega
  exact (Submodule.finrank_mono hsub).trans hTU

private theorem signRow_projectionError_zero {X : Type*} {n : ℕ}
    (f : X → Word n → ZMod 2) (x : X) :
    projectionError (matrixRowSpan (fun x y => binarySign (f x y)))
      (WithLp.toLp 2 fun y => binarySign (f x y)) = 0 := by
  have hx : (WithLp.toLp 2 fun y => binarySign (f x y)) ∈
      matrixRowSpan (fun x y => binarySign (f x y)) := Submodule.subset_span ⟨x, rfl⟩
  simp [projectionError, Submodule.starProjection_eq_self_iff.mpr hx]

private theorem exactRank_log_le {R r : ℕ} (h : R ≤ r + 1) :
    Real.logb 2 ((R : ℝ) + 2) ≤ 2 * Real.logb 2 ((r : ℝ) + 2) := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hR : (R : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast h
  calc
    Real.logb 2 ((R : ℝ) + 2) ≤ Real.logb 2 (((r : ℝ) + 2) ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith [sq_nonneg (r : ℝ)])
    _ = 2 * Real.logb 2 ((r : ℝ) + 2) := by rw [Real.logb_pow]; norm_num

/-- Corollary 1(1) at the exact sign row space, with cost in the truth-table rank. -/
theorem exact_rank_zero_error_protocol_truth_table {X : Type*} {n d : ℕ} (hd : 1 ≤ d)
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n d) :
    let V := matrixRowSpan (fun x y => binarySign (f x y))
    let W₀ : Submodule ℝ (Rows (Word n)) := V ⊔ Submodule.span ℝ {rowOne}
    let η : ℝ := 1 / (300 * (d : ℝ))
    let R := Module.finrank ℝ V
    let r := matrixRank (truthTable f)
    R ≤ r + 1 ∧
    (∀ x y,
      ∑ o : Option (Hist n (d - 1)),
        (match phase2Output W₀ (f x) (hdeg x) hd y o with
         | some b => if b ≠ f x y then actualHistDist W₀ η (f x) y (d - 1) o else 0
         | none => 0) = 0) ∧
    (∀ x y, actualHistDist W₀ η (f x) y (d - 1) none < 1 / 100) ∧
    ((∑ k ∈ Finset.range (d - 1),
        listSamplingRoundCost ((R + 1) ^ (2 ^ k)) η) +
      bitLen (4 * (R + 1) ^ (2 ^ (d - 1))) : ℝ) ≤
        200 * (2 : ℝ) ^ (d - 1) * Real.logb 2 ((r : ℝ) + 2) := by
  intro V W₀ η R r
  have hrank : R ≤ r + 1 := signMatrix_rank_le_truthTable_rank_add_one f
  obtain ⟨hcorrect, habort, hcost⟩ := exact_rank_zero_error_protocol hd f hdeg V
    (signRow_projectionError_zero f)
  refine ⟨hrank, hcorrect, habort, hcost.trans ?_⟩
  calc
    100 * (2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 2) ≤
        100 * (2 : ℝ) ^ (d - 1) * (2 * Real.logb 2 ((r : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (exactRank_log_le hrank) (by positivity)
    _ = _ := by ring

/-- Explicit polylogarithmic consequence in Corollary 1(1). The constant and exponent
are uniform for all functions with the given bound on one-sided degree. -/
theorem QuantumCommModel.corollary1_polylog_truth_table (M : QuantumCommModel)
    {X : Type} [Fintype X] {n d : ℕ} (hd : 1 ≤ d)
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n d)
    {c : ℝ} (hc : 0 ≤ c) (hr : 2 ≤ matrixRank (truthTable f))
    (hdegree : (d : ℝ) ≤ c * Real.logb 2 (Real.logb 2 ((matrixRank (truthTable f) : ℝ) + 2))) :
    M.QStar f ≤ 200 * (2 : ℝ) ^ (c + 1) * (Real.logb 2 (matrixRank (truthTable f) : ℝ)) ^ (c + 1) := by
  let r : ℝ := matrixRank (truthTable f)
  let R := matrixRank (fun x y => binarySign (f x y))
  let l := Real.logb 2 (r + 2)
  let l₀ := Real.logb 2 r
  have hr' : 2 ≤ r := by
    change (2 : ℝ) ≤ (matrixRank (truthTable f) : ℝ)
    exact_mod_cast hr
  have hlog₀ : 1 ≤ l₀ := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr'
  have hlog : 0 < l := lt_of_lt_of_le (by linarith : 0 < l₀)
    (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith))
  have hlogs : l ≤ 2 * l₀ := by
    rw [← show Real.logb 2 (r ^ (2 : ℕ)) = 2 * l₀ by rw [Real.logb_pow]; norm_num [l₀]]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by nlinarith [sq_nonneg (r - 2)])
  have hpow : (2 : ℝ) ^ (d - 1) ≤ l ^ c := by
    rw [← Real.rpow_natCast]
    calc
      (2 : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 l * c) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [mul_comm]
        exact (by exact_mod_cast Nat.sub_le d 1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ)).trans hdegree
      _ = l ^ c := by rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hlog]
  have hbase := M.theorem1_bound hd f hdeg (matrixRowSpan (fun x y => binarySign (f x y)))
    (fun x => (signRow_projectionError_zero f x).trans_le (by positivity))
  have hR : R ≤ matrixRank (truthTable f) + 1 := signMatrix_rank_le_truthTable_rank_add_one f
  change M.QStar f ≤ 200 * (2 : ℝ) ^ (c + 1) * l₀ ^ (c + 1)
  calc
    M.QStar f ≤ 100 * (2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 2) := hbase
    _ ≤ 200 * l ^ c * l := by
      calc
        _ ≤ 100 * l ^ c * (2 * l) := mul_le_mul
          (mul_le_mul_of_nonneg_left hpow (by norm_num)) (exactRank_log_le hR)
          (Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R])) (by positivity)
        _ = _ := by ring
    _ = 200 * l ^ (c + 1) := by rw [Real.rpow_add hlog, Real.rpow_one]; ring
    _ ≤ 200 * (2 * l₀) ^ (c + 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog.le hlogs (by linarith)) (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ l₀)]; ring

end InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank
