import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.DyadicForm
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.TailCount

/-! Lemma 6: the operator-norm bound for the batch-causal interaction matrices, and the certified
interval of the dyadic constant. -/

open MeasureTheory Real Filter Finset
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {n p : ℕ}

/-- The constant `S_dyad = Σ_{i ≥ 0} 2^{-i/2} √(1+i)`. -/
def dyadicConstant : ℝ := ∑' i : ℕ, (2:ℝ)^(-(i:ℝ)/2) * √(1 + (i:ℝ))

/-- `√((1+i)/2^i)`, the `i`-th term. -/
def dyadicTerm (i : ℕ) : ℝ := √((1 + (i:ℝ))/2^i)

theorem dyadicTerm_eq (i : ℕ) : (2:ℝ)^(-(i:ℝ)/2) * √(1 + (i:ℝ)) = dyadicTerm i := by
  have h : (2:ℝ)^(-(i:ℝ)/2) = (√((2:ℝ)^i))⁻¹ := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul two_pos.le, ← rpow_neg two_pos.le]
    congr 1
    ring
  unfold dyadicTerm
  rw [h, sqrt_div (by positivity), div_eq_mul_inv, mul_comm]

theorem dyadicTerm_nonneg (i : ℕ) : 0 ≤ dyadicTerm i := sqrt_nonneg _

/-- Geometric decay with ratio `3/4` from index `8` on. -/
theorem dyadicTerm_decay {N : ℕ} (hN : 8 ≤ N) (j : ℕ) :
    dyadicTerm (N + j) ≤ dyadicTerm N * (3/4)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : dyadicTerm (N + (j+1)) ≤ dyadicTerm (N + j) * (3/4) := by
      unfold dyadicTerm
      rw [show (3/4:ℝ) = √((3/4)^2) by rw [sqrt_sq (by norm_num)], ← sqrt_mul (by positivity)]
      refine sqrt_le_sqrt ?_
      rw [← add_assoc, pow_succ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hNR : (8:ℝ) ≤ N := by exact_mod_cast hN
      have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
      push_cast
      have h2 : (0:ℝ) < 2^(N+j) := by positivity
      nlinarith
    calc _ ≤ _ := h
      _ ≤ dyadicTerm N * (3/4)^j * (3/4) := by gcongr
      _ = _ := by rw [pow_succ]; ring

theorem dyadic_summable : Summable dyadicTerm := by
  rw [← summable_nat_add_iff 8]
  refine Summable.of_nonneg_of_le (fun j => dyadicTerm_nonneg _) (fun j => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left (dyadicTerm 8))
  rw [add_comm j 8]; exact dyadicTerm_decay le_rfl j

/-- The printed series converges absolutely. -/
theorem dyadicConstant_summable :
    Summable fun i : ℕ => |(2:ℝ)^(-(i:ℝ)/2) * √(1 + (i:ℝ))| := by
  refine dyadic_summable.congr fun i => ?_
  rw [dyadicTerm_eq, abs_of_nonneg (dyadicTerm_nonneg i)]

theorem dyadicConstant_eq : dyadicConstant = ∑' i, dyadicTerm i := tsum_congr dyadicTerm_eq

theorem dyadicConstant_nonneg : 0 ≤ dyadicConstant := by
  rw [dyadicConstant_eq]; exact tsum_nonneg dyadicTerm_nonneg

/-- `⌊10¹² √((1+i)/2^i)⌋` for `i < 80`. The table is checked by exact integer arithmetic below. -/
def dyadicTable : List ℕ := [
  1000000000000, 1000000000000, 866025403784, 707106781186, 559016994374,
  433012701892, 330718913883, 250000000000, 187500000000, 139754248593,
  103644524698, 76546554461, 56336738679, 41339864235, 30257682392,
  22097086912, 16105881350, 11718750000, 8513474499, 6176323555,
  4475171577, 3238891396, 2341714610, 1691455866, 1220703125,
  880261541, 634295950, 456745286, 328684375, 236388143,
  169914683, 122070312, 87655069, 62913599, 45136106,
  32368779, 23203897, 16627879, 11911388, 8529922,
  6106495, 4370284, 3126830, 2236564, 1599360,
  1143415, 817257, 584003, 417232, 298023,
  212831, 151962, 108482, 77428, 55254,
  39424, 28125, 20061, 14307, 10202,
  7273, 5185, 3696, 2634, 1877,
  1337, 952, 678, 483, 344,
  245, 174, 124, 88, 63,
  44, 31, 22, 16, 11]

theorem dyadicTable_correct : ∀ i < 80, (dyadicTable.getD i 0)^2 * 2^i ≤ (1+i) * 10^24 ∧
    (1+i) * 10^24 ≤ (dyadicTable.getD i 0 + 1)^2 * 2^i := by decide +kernel

theorem dyadicTable_sum : ∑ i ∈ range 80, dyadicTable.getD i 0 = 5861978010812 := by decide +kernel

theorem dyadicTerm_bounds {i : ℕ} (hi : i < 80) :
    (dyadicTable.getD i 0 : ℝ)/10^12 ≤ dyadicTerm i ∧ dyadicTerm i ≤ (dyadicTable.getD i 0 : ℝ)/10^12 + 1/10^12 := by
  obtain ⟨h1, h2⟩ := dyadicTable_correct i hi
  generalize dyadicTable.getD i 0 = a at *
  have h1' : (a:ℝ)^2 * 2^i ≤ (1+i) * 10^24 := by exact_mod_cast h1
  have h2' : (1+(i:ℝ)) * 10^24 ≤ (a+1)^2 * 2^i := by exact_mod_cast h2
  have hp : (0:ℝ) < 2^i := by positivity
  unfold dyadicTerm
  constructor
  · refine le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) hp]
    calc _ ≤ (1+(i:ℝ)) * 10^24 := h1'
      _ = _ := by norm_num
  · rw [← add_div]
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ hp (by positivity)]
    calc (1+(i:ℝ)) * (10^12)^2 = (1+(i:ℝ)) * 10^24 := by norm_num
      _ ≤ _ := h2'

/-- The printed interval `S_dyad ∈ [5.861978, 5.861979]`. -/
theorem dyadicConstant_mem : dyadicConstant ∈ Set.Icc (5.861978:ℝ) 5.861979 := by
  have hsplit := dyadic_summable.sum_add_tsum_nat_add 80
  have hsum : ((∑ i ∈ range 80, dyadicTable.getD i 0 : ℕ) : ℝ) = 5861978010812 := by
    rw [dyadicTable_sum]; norm_num
  push_cast at hsum
  have hlow : ∑ i ∈ range 80, (dyadicTable.getD i 0 : ℝ)/10^12 ≤ ∑ i ∈ range 80, dyadicTerm i :=
    sum_le_sum fun i hi => (dyadicTerm_bounds (mem_range.mp hi)).1
  have hup : ∑ i ∈ range 80, dyadicTerm i ≤ ∑ i ∈ range 80, ((dyadicTable.getD i 0 : ℝ)/10^12 + 1/10^12) :=
    sum_le_sum fun i hi => (dyadicTerm_bounds (mem_range.mp hi)).2
  rw [← sum_div, hsum] at hlow
  rw [sum_add_distrib, ← sum_div, hsum, sum_const, card_range, nsmul_eq_mul] at hup
  have hg : Summable fun j : ℕ => dyadicTerm 80 * (3/4:ℝ)^j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail0 : 0 ≤ ∑' j, dyadicTerm (j + 80) := tsum_nonneg fun j => dyadicTerm_nonneg _
  have htail : ∑' j, dyadicTerm (j + 80) ≤ 4 * dyadicTerm 80 := by
    have h1 : ∑' j, dyadicTerm (j + 80) ≤ ∑' j : ℕ, dyadicTerm 80 * (3/4:ℝ)^j := by
      refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff 80).mpr dyadic_summable) hg
      rw [add_comm j 80]; exact dyadicTerm_decay (by norm_num) j
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
    refine h1.trans (le_of_eq ?_); ring
  have h80 : dyadicTerm 80 ≤ 1/10^11 := by
    unfold dyadicTerm
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    norm_num
  rw [dyadicConstant_eq, ← hsplit]
  constructor
  · refine le_trans ?_ (add_le_add hlow htail0)
    norm_num
  · refine (add_le_add hup (htail.trans (mul_le_mul_of_nonneg_left h80 (by norm_num)))).trans ?_
    norm_num

/-- The ratio `δ_{2^m/2^i}(D) ≤ 2^{-i/2} √(1+i) δ_{2^m}(D)`. -/
theorem gramDelta_dyadic_ratio {n D m i : ℕ} (him : i ≤ m) (hD : 2^m ≤ D) :
    gramDelta n (2^(m-i)) D ≤ dyadicTerm i * gramDelta n (2^m) D := by
  have hD0 : 0 < D := (Nat.two_pow_pos m).trans_le hD
  have hmi : 2^m = 2^(m-i) * 2^i := by rw [← pow_add]; congr 1; omega
  have hlog : (1:ℝ) ≤ 1 + log D - log ((2^m : ℕ):ℝ) := by
    have h1 : log ((2^m : ℕ):ℝ) ≤ log D :=
      log_le_log (by exact_mod_cast Nat.two_pow_pos m) (by exact_mod_cast hD)
    linarith
  have hl2 : log (2:ℝ) ≤ 1 := (log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have hsplit : log ((2^m : ℕ):ℝ) = log ((2^(m-i) : ℕ):ℝ) + i * log 2 := by
    rw [hmi, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    congr 1
    push_cast
    rw [log_pow]
  have hscale : entropyScale D (2^(m-i)) ≤ (1 + (i:ℝ))/2^i * entropyScale D (2^m) := by
    unfold entropyScale
    rw [log_e_div (Nat.two_pow_pos _) hD0, log_e_div (Nat.two_pow_pos _) hD0]
    have h1 : ((2^m : ℕ):ℝ) = ((2^(m-i) : ℕ):ℝ) * 2^i := by rw [hmi]; push_cast; ring
    have h2 : 1 + log D - log ((2^(m-i) : ℕ):ℝ) ≤ (1+(i:ℝ)) * (1 + log D - log ((2^m : ℕ):ℝ)) := by
      have h3 : (i:ℝ) * log 2 ≤ i * (1 + log D - log ((2^m : ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_left (hl2.trans hlog) (Nat.cast_nonneg _)
      linarith
    calc _ ≤ ((2^(m-i) : ℕ):ℝ) * ((1+(i:ℝ)) * (1 + log D - log ((2^m : ℕ):ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = _ := by
          generalize log ((2^m : ℕ):ℝ) = w
          rw [h1]; field_simp
  unfold gramDelta dyadicTerm
  have hE : 0 ≤ entropyScale D (2^m) := entropyScale_nonneg hD
  calc 100 * √(entropyScale D (2^(m-i)) / n) ≤ 100 * √((1 + (i:ℝ))/2^i * (entropyScale D (2^m) / n)) := by
        refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by norm_num)
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hscale (Nat.cast_nonneg _)
    _ = _ := by rw [sqrt_mul (by positivity)]; ring

/-- `Σ_{i<m} 2 δ_{2^{i+1}}(D) ≤ 2 S_dyad δ_{2^m}(D)`. -/
theorem dyadic_sum_le {n D m : ℕ} (hD : 2^m ≤ D) :
    ∑ i ∈ range m, 2 * gramDelta n (2^(i+1)) D ≤ 2 * dyadicConstant * gramDelta n (2^m) D := by
  have hδ := gramDelta_nonneg n (2^m) D
  have h1 : ∑ i ∈ range m, 2 * gramDelta n (2^(i+1)) D = ∑ i ∈ range m, 2 * gramDelta n (2^(m-i)) D := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show m - 1 - i + 1 = m - i by omega]
  rw [h1, dyadicConstant_eq]
  calc _ ≤ ∑ i ∈ range m, 2 * (dyadicTerm i * gramDelta n (2^m) D) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (gramDelta_dyadic_ratio (mem_range.mp hi).le hD) two_pos.le
    _ = 2 * (∑ i ∈ range m, dyadicTerm i) * gramDelta n (2^m) D := by
        rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ two_pos.le) hδ
        exact dyadic_summable.sum_le_tsum _ fun i _ => dyadicTerm_nonneg i

/-- The smallest power of two that is at least `max(N,1)`. -/
def dyadicSize (N : ℕ) : ℕ := 2^(Nat.clog 2 N)

theorem le_dyadicSize (N : ℕ) : N ≤ dyadicSize N := Nat.le_pow_clog one_lt_two N

/-- `dyadicSize N` is the least power of two at or above `max(N,1)`. -/
theorem dyadicSize_least (N m : ℕ) (h : max N 1 ≤ 2^m) : dyadicSize N ≤ 2^m :=
  Nat.pow_le_pow_right two_pos ((Nat.clog_le_iff_le_pow one_lt_two).mpr ((le_max_left _ _).trans h))

theorem dyadicSize_lt {N : ℕ} (hN : 1 ≤ N) : dyadicSize N < 2*N := by
  unfold dyadicSize
  rcases Nat.lt_or_ge 1 N with h | h
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    have h2 : 0 < Nat.clog 2 N := Nat.clog_pos one_lt_two h
    have h3 : 2^(Nat.clog 2 N) = 2 * 2^(Nat.clog 2 N).pred := by
      rw [← pow_succ']
      congr 1
      exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · have : N = 1 := le_antisymm h hN
    subst this; simp

/-- The batch-causal matrix `Γ_{j,u} = G_{j,u} 1{r(u) < r(j)}` with rows `P` and columns `Q`. -/
def causalMatrix (X : Matrix (Fin n) (Fin p) ℝ) (r : Fin p → ℕ) (P Q : Finset (Fin p)) : Matrix P Q ℝ :=
  fun j u => if r u.1 < r j.1 then gramMatrix X j.1 u.1 else 0

theorem causalForm_extend (X : Matrix (Fin n) (Fin p) ℝ) (r : Fin p → ℕ) {P Q A : Finset (Fin p)}
    (hP : P ⊆ A) (hQ : Q ⊆ A) (x : P → ℝ) (y : Q → ℝ) :
    x ⬝ᵥ (causalMatrix X r P Q).mulVec y = causalForm X r A (extendZero P x) (extendZero Q y) := by
  unfold causalForm
  rw [← sum_subset hP fun j _ hj => sum_eq_zero fun u _ => by simp [extendZero, hj]]
  rw [← sum_coe_sort P]
  simp only [dotProduct, Matrix.mulVec, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_subset hQ fun u _ hu => by simp [extendZero, hu], ← sum_coe_sort Q]
  refine sum_congr rfl fun u _ => ?_
  simp only [causalMatrix, extendZero, j.2, u.2, dif_pos, Subtype.coe_eta]
  split_ifs <;> ring

theorem restrictNorm_extend {P A : Finset (Fin p)} (hP : P ⊆ A) (x : P → ℝ) :
    restrictNorm A (extendZero P x) = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ P)‖ := by
  rw [← vecNorm_extendZero]
  unfold restrictNorm
  rw [← sqrt_sq (vecNorm_nonneg _), vecNorm_sq]
  congr 1
  exact sum_subset (subset_univ A) fun j _ hj => by
    simp [extendZero, show j ∉ P from fun h => hj (hP h)]

/-- Operator-norm bound for a causal matrix with rows `P` and columns `Q` inside `A`. -/
theorem causalMatrix_norm_le {X : Matrix (Fin n) (Fin p) ℝ} (r : Fin p → ℕ) {P Q A : Finset (Fin p)}
    (hP : P ⊆ A) (hQ : Q ⊆ A) {k D : ℕ} (hkD : k ≤ D) (hA : dyadicSize A.card ≤ k)
    (hG : ∀ s, 1 ≤ s → s ≤ k → ∀ U ⊆ P ∪ Q, U.card ≤ s → ‖gramBlock X U U - 1‖ ≤ gramDelta n s D) :
    ‖causalMatrix X r P Q‖ ≤ 2 * dyadicConstant * gramDelta n (dyadicSize A.card) D := by
  have hC : 0 ≤ 2 * dyadicConstant * gramDelta n (dyadicSize A.card) D :=
    mul_nonneg (mul_nonneg two_pos.le dyadicConstant_nonneg) (gramDelta_nonneg _ _ _)
  refine opNorm_le_of_form _ hC fun x y => ?_
  rw [causalForm_extend X r hP hQ, mul_assoc, ← restrictNorm_extend hP, ← restrictNorm_extend hQ]
  have h := causalForm_le (X := X) r (P := P) (Q := Q) (k := k) (d := fun s => gramDelta n s D)
    (x := extendZero P x) (y := extendZero Q y) (fun j hj => by simp [extendZero, hj])
    (fun j hj => by simp [extendZero, hj]) hG (Nat.clog 2 A.card) hA A (le_dyadicSize _)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (restrictNorm_nonneg _ _) (restrictNorm_nonneg _ _)))
  exact dyadic_sum_le (hA.trans hkD)

/-- Lemma 6. On the event of Lemma 1, for `B ⊆ S`, `F` disjoint from `S`, any batch index `r` and
`D₀ = 2^{⌈log₂ max(|B ∪ F|,1)⌉} ≤ k`, the batch-causal matrices satisfy the dyadic bounds. -/
theorem dyadic_operator_norm {k : ℕ} {σ : ℝ} {S : Finset (Fin p)} (hS : S.card = k) {ω : Sample n p}
    (hω : ω ∈ GramEvent k σ S) {B F' : Finset (Fin p)} (hB : B ⊆ S) (hF : Disjoint F' S)
    (r : Fin p → ℕ) (hD : dyadicSize (B ∪ F').card ≤ k) :
    ‖causalMatrix ω.1 r B B‖ ≤ 2 * dyadicConstant * gramDelta n (dyadicSize (B ∪ F').card) k ∧
    ‖causalMatrix ω.1 r B F'‖ ≤ 2 * dyadicConstant * gramDelta n (dyadicSize (B ∪ F').card) p := by
  have hkp : k ≤ p := by rw [← hS]; exact (card_le_univ S).trans_eq (Fintype.card_fin p)
  constructor
  · refine causalMatrix_norm_le r subset_union_left subset_union_left le_rfl hD fun s h1 h2 U hU hUs => ?_
    exact hω.1 s h1 h2 U (hU.trans (union_subset hB hB)) hUs
  · exact causalMatrix_norm_le r subset_union_left subset_union_right hkp hD fun s h1 h2 U _ hUs =>
      hω.2.1 s h1 h2 U hUs

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
