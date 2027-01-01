module
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.MeasureTheory.Measure.Real
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Lobatto
/-! Weighted allocation in Theorem 2(b). All q's are inverse error
tolerances. A single square-root schedule works in both copy regimes,
because the total squared cost may absorb two powers of log n.
We use separate endpoint calls and bound the unboosted sum of charges.
No oracle implementation or median amplification theorem is assumed here. -/
@[expose] public section
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Lobatto

def allocation (n : ℕ) (L ε : ℝ) (j : ℕ) :=
  8*L*n*(log n+3)/ε * √|weight n j|

def bill (n : ℕ) (L ε : ℝ) (f : ℝ → ℝ) :=
  ∑ j ∈ range (n+1), f (allocation n L ε j) + 2*f (8/ε)

def samplePrice (R t x : ℝ) := R*x^2 / (t*max x t) + t*x^2

lemma log_pad {n : ℕ} (hn : 0 < n) : 3 ≤ log n + 3 :=
  le_add_of_nonneg_left (log_nonneg (by exact_mod_cast hn))

lemma min_weight {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    1/2 ≤ |weight n j| := by
  rcases hj.eq_or_lt with rfl|h
  · rw [diagonal_weight hn]
    have hn' : 1 ≤ (j:ℝ) := by exact_mod_cast hn
    nlinarith [neg_le_abs (-(2*(j:ℝ)^2+1)/6)]
  have he := coefficient_abs hn h
  have ht : (if j=0 then (2:ℝ) else 1)*(1+node n j) ≤ 4 := by
    unfold node
    split <;> linarith [cos_le_one (j*π/n)]
  linarith only [he,mul_le_mul_of_nonneg_left ht (abs_nonneg (weight n j))]

lemma allocation_gt {n j : ℕ} {L ε : ℝ} (hn : 0 < n) (hj : j ≤ n)
    (hl : 1 ≤ L) (he : 0 < ε) (he' : ε < 1) : 1 < allocation n L ε j := by
  have hs : 1/2 ≤ √|weight n j| := by
    nlinarith only [sq_sqrt (abs_nonneg (weight n j)),min_weight hn hj,
      sqrt_nonneg |weight n j|]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 1 ≤ L*n := one_le_mul_of_one_le_of_one_le hl hn'
  have ht := mul_le_mul h (log_pad hn) (by norm_num) (by positivity)
  unfold allocation
  rw [div_mul_eq_mul_div,lt_div_iff₀ he]
  linarith only [he',mul_le_mul ht hs (by norm_num)
    (by have := log_pad hn; positivity)]

lemma allocation_error {n : ℕ} {L ε : ℝ} (hn : 0 < n)
    (hl : 1 ≤ L) (he : 0 < ε) (he' : ε < 1)
    (f g : ℕ → ℝ) (h : ∀ j ≤ n, |g j - f j| ≤ (allocation n L ε j)⁻¹) :
    |4*L*(∑ j ∈ range (n+1), weight n j * g j)
      - 4*L*(∑ j ∈ range (n+1), weight n j * f j)| ≤ ε/2 := by
  have ht := log_pad hn
  have hp : 0 < (n:ℝ)*(log n+3) := by positivity
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 4*L)]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ 4*L)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (n+1), √|weight n j| * (ε/(2*(n:ℝ)*(log n+3))) := by
      refine sum_le_sum fun j hj => ?_
      have hj := Nat.le_of_lt_succ (mem_range.mp hj)
      have ha := allocation_gt hn hj hl he he'
      rw [← mul_sub, abs_mul]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _))
        (by positivity : 0 ≤ 4*L)).trans_eq
      rw [← mul_assoc, ← div_eq_mul_inv, div_eq_iff (zero_lt_one.trans ha).ne']
      unfold allocation
      field_simp
      ring_nf
      rw [sq_sqrt (abs_nonneg _)]
    _ ≤ ε/2 := by
      rw [← sum_mul]
      apply (mul_le_mul_of_nonneg_right (root_sum hn) (by positivity :
        0 ≤ ε/(2*(n:ℝ)*(log n+3)))).trans_eq
      field_simp

lemma weighted_estimator {n : ℕ} {L ε : ℝ} (hn : 0 < n)
    (hl : 1 ≤ L) (he : 0 < ε) (he' : ε < 1)
    (f g : ℕ → ℝ) (h : ∀ j ≤ n, |g j - f j| ≤ (allocation n L ε j)⁻¹)
    {A B A' B' D : ℝ} (ha : |A'-A| ≤ (8/ε)⁻¹) (hb : |B'-B| ≤ (8/ε)⁻¹)
    (hd : |B+4*L*(∑ j ∈ range (n+1), weight n j * f j)-A-D| ≤ ε/4) :
    |B'+4*L*(∑ j ∈ range (n+1), weight n j * g j)-A'-D| ≤ ε := by
  rw [inv_div] at ha hb
  have hh := allocation_error hn hl he he' f g h
  rw [abs_le] at ha hb hd hh ⊢
  constructor <;> linarith

lemma endpoints_cost {n : ℕ} {L ε : ℝ} (hn : 0 < n) (hl : 1 ≤ L) (he : 0 < ε) :
    8/ε ≤ 8*(L*(n:ℝ)^2/ε) ∧ 1 ≤ (log n+3)^2 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
      (one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ hn'))) he.le
  · nlinarith only [log_pad hn]

lemma linear_bill {n : ℕ} {L ε : ℝ} (hn : 0 < n) (hl : 1 ≤ L) (he : 0 < ε) :
    bill n L ε id ≤ 24*(log n+3)^2*(L*(n:ℝ)^2/ε) := by
  obtain ⟨he₁,he₂⟩ := endpoints_cost hn hl he
  have ht := log_pad hn
  have h := mul_le_mul_of_nonneg_left (root_sum hn)
    (show 0 ≤ 8*L*n*(log n+3)/ε by positivity)
  have hb := mul_le_mul_of_nonneg_right he₂ (show 0 ≤ L*(n:ℝ)^2/ε by positivity)
  simp only [bill,id_eq,allocation,← mul_sum]
  linear_combination 2 * he₁ + h + 16 * hb

lemma quadratic_bill {n : ℕ} {L ε : ℝ} (hn : 0 < n) (hl : 1 ≤ L) (he : 0 < ε) :
    bill n L ε (fun x => x^2) ≤ 192*(log n+3)^2*(L*(n:ℝ)^2/ε)^2 := by
  obtain ⟨he₁,he₂⟩ := endpoints_cost hn hl he
  have hb := mul_le_mul_of_nonneg_right he₂ (sq_nonneg (L*(n:ℝ)^2/ε))
  simp only [bill,allocation, mul_pow (8*L*n*(log n+3)/ε),sq_sqrt (abs_nonneg _),← mul_sum,weight_sum hn]
  have hu := pow_le_pow_left₀ (by positivity) he₁ 2
  linear_combination 2*hu+128*hb

lemma bill_bound {n : ℕ} {L ε : ℝ} (hn : 0 < n) (hl : 1 ≤ L) (he : 0 < ε)
    (he' : ε < 1) (f : ℝ → ℝ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ∀ x > 1, f x ≤ c*x + d*x^2) :
    bill n L ε f ≤ 192*(log n+3)^2*(c*(L*(n:ℝ)^2/ε)+d*(L*(n:ℝ)^2/ε)^2) := by
  have h : bill n L ε f ≤ c*bill n L ε id + d*bill n L ε (fun x => x^2) := by
    have hs := sum_le_sum (s:=range (n+1)) (fun j hj =>
      hf (allocation n L ε j) (allocation_gt hn (Nat.le_of_lt_succ (mem_range.mp hj)) hl he he'))
    rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
    have ht := hf (8/ε) (by exact (lt_div_iff₀ he).mpr (by linarith))
    simp only [bill,id_eq]
    linarith only [hs,ht]
  apply h.trans
  have hp : 0 ≤ c*(log n+3)^2*(L*(n:ℝ)^2/ε) := by positivity
  linarith only [mul_le_mul_of_nonneg_left (linear_bill hn hl he) hc,
    mul_le_mul_of_nonneg_left (quadratic_bill hn hl he) hd,hp]

/-- The Chen–Gao–Wang charge, with R = r² and t = log² r, written
using inverse precisions. -/
lemma price_identity {x t : ℝ} (R : ℝ) (hx : 0 < x) (ht : 0 < t) :
    samplePrice R t x = R/(x⁻¹*t*max 1 (x⁻¹*t)) + t/(x⁻¹)^2 := by
  have hm : max 1 (x⁻¹*t) = x⁻¹*max x t := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne']
  rw [hm,samplePrice]
  have hp : 0 < max x t := ht.trans_le (le_max_right _ _)
  field_simp

theorem copy_bill {n : ℕ} {L ε R t : ℝ} (hn : 0 < n) (hl : 1 ≤ L)
    (he : 0 < ε) (he' : ε < 1) (hr : 0 ≤ R) (ht : 0 < t) :
    bill n L ε (samplePrice R t) ≤ 192*(log n+3)^2*samplePrice R t (L*(n:ℝ)^2/ε) := by
  let A := L*(n:ℝ)^2/ε
  have hp : 0 < A := by unfold A;positivity
  change _ ≤ 192*(log n+3)^2*samplePrice R t A
  rcases le_total t A with h|h
  · have h₁ (x : ℝ) (hx : 1 < x) : samplePrice R t x ≤ R/t*x + t*x^2 := by
      have hx₀ := zero_lt_one.trans hx
      unfold samplePrice
      gcongr
      apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ R*x^2)
        (by positivity : 0 < t*x) (mul_le_mul_of_nonneg_left (le_max_left x t) ht.le)).trans_eq
      field_simp
    apply (bill_bound hn hl he he' _ (by positivity) ht.le h₁).trans_eq
    rw [samplePrice,max_eq_left h]
    unfold A at *
    field_simp
  · have h₂ (x : ℝ) (_hx : 1 < x) : samplePrice R t x ≤ 0*x+(R/t^2+t)*x^2 := by
      apply (add_le_add_left (div_le_div_of_nonneg_left (by positivity : 0 ≤ R*x^2)
        (by positivity : 0 < t*t) (mul_le_mul_of_nonneg_left (le_max_right x t) ht.le))
        (t*x^2)).trans_eq
      ring
    apply (bill_bound hn hl he he' _ le_rfl (by positivity) h₂).trans_eq
    rw [samplePrice,max_eq_right h]
    unfold A at *
    ring

theorem query_bill {n : ℕ} {L ε r : ℝ} (hn : 0 < n) (hl : 1 ≤ L)
    (he : 0 < ε) (hr : 0 ≤ r) :
    bill n L ε (fun x => r*x) ≤ 24*(log n+3)^2*(r*(L*(n:ℝ)^2/ε)) := by
  have h := mul_le_mul_of_nonneg_left (linear_bill hn hl he) hr
  simp only [bill,id_eq,← mul_sum] at h ⊢
  linarith only [h]

open MeasureTheory

/-- Joint output bound after boosting each call to failure probability
1/(4(n+3)). No independence of the different calls is needed here. -/
theorem weighted_failure {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {L ε : ℝ} (hn : 0 < n) (hl : 1 ≤ L) (he : 0 < ε) (he' : ε < 1)
    (f : ℕ → ℝ) (g : Ω → ℕ → ℝ) (A' B' : Ω → ℝ) {A B D : ℝ}
    (h : ∀ j ≤ n, μ.real {u | (allocation n L ε j)⁻¹ < |g u j - f j|} ≤ 1/(4*(n+3:ℝ)))
    (ha : μ.real {u | (8/ε)⁻¹ < |A' u - A|} ≤ 1/(4*(n+3:ℝ)))
    (hb : μ.real {u | (8/ε)⁻¹ < |B' u - B|} ≤ 1/(4*(n+3:ℝ)))
    (hd : |B+4*L*(∑ j ∈ range (n+1), weight n j * f j)-A-D| ≤ ε/4) :
    μ.real {u | ε < |B' u+4*L*(∑ j ∈ range (n+1), weight n j * g u j)-A' u-D|} ≤ 1/4 := by
  let s := fun j => {u | (allocation n L ε j)⁻¹ < |g u j - f j|}
  let a := {u | (8/ε)⁻¹ < |A' u - A|}
  let b := {u | (8/ε)⁻¹ < |B' u - B|}
  let U := ⋃ j ∈ range (n+1), s j
  have hs : μ.real U ≤ ((n:ℝ)+1)*(1/(4*(n+3:ℝ))) := by
    apply (measureReal_biUnion_finset_le (μ:=μ) (range (n+1)) s).trans
    apply (sum_le_sum (s:=range (n+1))
      (fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj)))).trans_eq
    simp
  apply le_trans (b:=μ.real (U ∪ (a ∪ b)))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro u hu
    by_contra hh
    rw [Set.mem_union,Set.mem_union,not_or,not_or] at hh
    have hu' : ∀ j ≤ n, |g u j - f j| ≤ (allocation n L ε j)⁻¹ := by
      intro j hj
      exact le_of_not_gt fun h' => hh.1 (Set.mem_biUnion (mem_range.mpr (Nat.lt_succ_of_le hj)) h')
    exact (not_lt.mpr (weighted_estimator hn hl he he' f (g u) hu'
      (le_of_not_gt hh.2.1) (le_of_not_gt hh.2.2) hd)) hu
  · apply (measureReal_union_le U (a ∪ b)).trans
    apply (add_le_add hs ((measureReal_union_le a b).trans (add_le_add ha hb))).trans_eq
    field_simp
    ring


def center (k : ℕ) : Fin (2*k+1) := ⟨k,by omega⟩
def median {k : ℕ} (x : Fin (2*k+1) → ℝ) := x (Tuple.sort x (center k))
def penalty (a δ x : ℝ) := if δ < |x-a| then (2:ℝ) else 1

lemma median_penalty {k : ℕ} (x : Fin (2*k+1) → ℝ) {a δ : ℝ}
    (h : δ < |median x - a|) :
    2^(k+1) ≤ ∏ i, penalty a δ (x i) := by
  rw [← Equiv.prod_comp (Tuple.sort x) (fun i => penalty a δ (x i))]
  have hs (s : Finset (Fin (2*k+1))) (hc : s.card = k+1)
      (hb : ∀ i ∈ s, δ < |x (Tuple.sort x i)-a|) :
      2^(k+1) ≤ ∏ i, penalty a δ (x (Tuple.sort x i)) := by
    calc
      _ = ∏ _i ∈ s, (2:ℝ) := by rw [prod_const,hc]
      _ = ∏ i ∈ s, penalty a δ (x (Tuple.sort x i)) :=
        prod_congr rfl fun i hi => by rw [penalty,ite_eq_left (hb i hi)]
      _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
        (fun i _ => by unfold penalty;split <;> norm_num)
        (fun i _ _ => by unfold penalty;split <;> norm_num)
  have hm := Tuple.monotone_sort x
  rw [lt_abs] at h
  rcases h with h|h
  · apply hs (Ici (center k)) (by rw [Fin.card_Ici];unfold center;simp;omega)
    intro i hi
    have h₁ : median x ≤ x (Tuple.sort x i) := hm (mem_Ici.mp hi)
    linarith [le_abs_self (x (Tuple.sort x i)-a)]
  · apply hs (Iic (center k)) (by rw [Fin.card_Iic];rfl)
    intro i hi
    have h₁ : x (Tuple.sort x i) ≤ median x := hm (mem_Iic.mp hi)
    linarith [neg_le_abs (x (Tuple.sort x i)-a)]

lemma repetitions {k n : ℕ} (hk : 9 * log (4*((n:ℝ)+3)) ≤ k) :
    (8/9:ℝ)^k ≤ 1/(4*((n:ℝ)+3)) := by
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
    log_div one_ne_zero (by positivity),log_one]
  linarith only [hk,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ)<8/9 by norm_num))
    (Nat.cast_nonneg (α:=ℝ) k)]

/-- Median amplification for a finite output law, including arbitrary
ties. The k parameter is half the odd number of repetitions rounded down. -/
lemma median_failure {ι : Type} [Fintype ι] (p y : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) {a δ : ℝ}
    (hf : (∑ i, if δ < |y i - a| then p i else 0) ≤ 1/3)
    {n k : ℕ} (hk : 9 * log (4*((n:ℝ)+3)) ≤ k) :
    (∑ x : Fin (2*k+1) → ι, if δ < |median (y ∘ x) - a| then ∏ i, p (x i) else 0) ≤
      1/(4*((n:ℝ)+3)) := by
  have he : (∑ i, p i * penalty a δ (y i)) ≤ 4/3 := by
    calc
      _ = ∑ i, (p i + if δ < |y i-a| then p i else 0) := by
        apply sum_congr rfl
        intro i _
        unfold penalty
        split <;> ring
      _ ≤ _ := by rw [sum_add_distrib,hp₁];linarith
  apply le_trans _ (repetitions hk)
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(k+1) by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ x : Fin (2*k+1) → ι, ∏ i, (p (x i) * penalty a δ (y (x i))) := by
      apply sum_le_sum
      intro x _
      split
      · rename_i h
        rw [prod_mul_distrib,mul_comm]
        exact mul_le_mul_of_nonneg_left (median_penalty (y ∘ x) h) (prod_nonneg fun _ _ => hp _)
      · rw [mul_zero]
        exact prod_nonneg fun _ _ => mul_nonneg (hp _) (by unfold penalty;split <;> norm_num)
    _ = (∑ i, p i * penalty a δ (y i))^(2*k+1) := by
      rw [← Fintype.prod_sum (fun (_ : Fin (2*k+1)) (i : ι) => p i * penalty a δ (y i))]
      simp
    _ ≤ (4/3:ℝ)^(2*k+1) := pow_le_pow_left₀
      (sum_nonneg fun _ _ => mul_nonneg (hp _) (by unfold penalty;split <;> norm_num)) he _
    _ ≤ _ := by
      rw [pow_succ,pow_mul,pow_succ (2:ℝ) k, mul_right_comm ((2:ℝ)^k), ← mul_pow]
      norm_num

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Lobatto
end
