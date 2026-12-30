import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixRegion
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Theorem4Breakdown

/-! # A polynomial spectral estimate at a flat state

For nonnegative eigenvalues x with sum one and c=1/d, the moments
x(1−x/c)^2 and x(1−x/c)^6 control the entropy expansion without sorting
the eigenvalues. The first bounds both the small mass and the quadratic
deviations of the large eigenvalues. The second estimates the small mass
up to fourth order in the perturbation.
-/
noncomputable section
open Finset Filter Topology
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral

def defect (c x : ℝ) := x * (1 - x / c)^2
def signal (c x : ℝ) := x * (1 - x / c)^6
def large (c x : ℝ) : ℕ := if x < c/2 then 0 else 1

lemma deviation {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    (x - c * large c x)^2 ≤ 2 * c * defect c x := by
  have h : 2 * c * defect c x = 2 * x * (x - c)^2 / c := by
    unfold defect
    field_simp
    ring
  rw [h,le_div_iff₀ hc]
  unfold large
  split
  · simp only [Nat.cast_zero,mul_zero,sub_zero]
    have hh : x * c ≤ 2 * (x-c)^2 := by nlinarith [sq_nonneg (x-c/2)]
    nlinarith [mul_le_mul_of_nonneg_left hh hx]
  · simp only [Nat.cast_one,mul_one]
    nlinarith [sq_nonneg (x-c)]

lemma signal_error {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (h : defect c x ≤ c/8) :
    |signal c x - (if x < c/2 then x else 0)| ≤ 96 / c * (defect c x)^2 := by
  let u := 1 - x / c
  have hu : x = c * (1-u) := by unfold u; field_simp; ring
  have hd : defect c x = x * u^2 := rfl
  have hs : signal c x = x * u^6 := rfl
  rw [hs,hd]
  split
  · rename_i hx'
    have h1 : 1/2 ≤ u := by nlinarith
    have h2 : u ≤ 1 := by nlinarith
    have h3 : ∀ n : ℕ, u^n ≤ 1 := fun n => pow_le_one₀ (by linarith) h2
    have h4 : 1/16 ≤ u^4 := by
      convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h1 4 using 1
      norm_num
    rw [abs_of_nonpos (by nlinarith [mul_le_mul_of_nonneg_left (h3 6) hx])]
    have ht : 1 - u^6 ≤ 6 * (1-u) := by
      have hm : u^5 + u^4 + u^3 + u^2 + u + 1 ≤ 6 := by linarith [h3 5,h3 4,h3 3,h3 2]
      nlinarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h2)]
    have hr : 1-u = x/c := (eq_div_iff hc.ne').mpr (by linarith)
    rw [hr] at ht
    calc
      _ ≤ x * (6 * (x/c)) := by nlinarith [mul_le_mul_of_nonneg_left ht hx]
      _ ≤ _ := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg x)]
  · rename_i hx'
    have h1 : u^2 ≤ 1/4 := by
      rw [hd] at h
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hx') (sq_nonneg u)]
    rw [sub_zero,abs_of_nonneg (by positivity)]
    calc
      _ ≤ x * u^4 := by nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ x*u^4 by positivity)]
      _ ≤ _ := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right (show c ≤ x*96 by linarith) (show 0 ≤ x*u^4 by positivity)]

lemma neg_cont : Continuous negPLogP := by
  have hm : Continuous (fun x : ℝ => -(x * Real.log x) / Real.log 2) :=
    Real.continuous_mul_log.neg.div_const _
  have hp : Continuous (fun x : ℝ => -x * log2 x) :=
    hm.congr fun x => by unfold log2; ring
  exact Continuous.if_le continuous_const hp continuous_id continuous_const
    (fun x h => by change x = 0 at h; simp [h])

lemma scale_entropy {x ε : ℝ} (hx : 0 ≤ x) (he : 0 < ε) :
    negPLogP x = ε^2 * negPLogP (x/ε^2) + 2 * x * log2 (1/ε) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h,negPLogP]
  simp only [negPLogP,not_le.mpr h,not_le.mpr (div_pos h (sq_pos_of_pos he)),↓reduceIte,
    log2, one_div,Real.log_inv,Real.log_div h.ne' (sq_pos_of_pos he).ne',Real.log_pow]
  push_cast
  field_simp
  ring

def linearized (c x : ℝ) := -x * log2 c + (c * large c x - x) / Real.log 2

lemma near_flat (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ε : ℝ, 0 ≤ x → 0 < ε → ε ≤ 1 →
      defect c x ≤ c/8 → defect c x ≤ C * ε^2 →
      |negPLogP x - (linearized c x + 2 * signal c x * log2 (1/ε))| ≤ K * ε^2 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 4*C)).exists_bound_of_continuousOn
    neg_cont.continuousOn
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let J := |M| + 4*C*(|log2 c| + 1/Real.log 2) + 4*C / Real.log 2
  refine ⟨J + 192 * C^2 / (c * Real.log 2), by unfold J; positivity,?_⟩
  intro x ε hx he he' hd ht
  have hs := signal_error hc hx hd
  have hd0 : 0 ≤ defect c x := by unfold defect; positivity
  have hl' : 0 ≤ log2 (1/ε) :=
    div_nonneg (Real.log_nonneg ((one_le_div he).mpr he')) hl.le
  have hlu : log2 (1/ε) ≤ (1/ε)/Real.log 2 :=
    div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1/ε)]) hl.le
  let v := if x < c/2 then x else 0
  have hsig : |2 * (signal c x - v) * log2 (1/ε)| ≤ 192*C^2/(c*Real.log 2)*ε^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hl',abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2 * (96/c * (C * ε^2)^2) * ((1/ε)/Real.log 2) := by
        have hh : |signal c x - v| ≤ 96/c * (C * ε^2)^2 :=
          hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 ht _) (by positivity))
        gcongr
      _ = 192*C^2/(c*Real.log 2)*ε^2*ε := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) he'
  have hbase : |negPLogP x - (linearized c x + 2*v*log2 (1/ε))| ≤ J * ε^2 := by
    have hh := deviation hc hx
    by_cases h : x < c/2
    · have hu : x ≤ 4*C*ε^2 := by
        have hw : 1/2 ≤ 1-x/c := by rw [le_sub_comm]; exact (div_le_iff₀ hc).mpr (by linarith)
        unfold defect at ht
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hw 2) hx]
      have hb := hM (x/ε^2) ⟨by positivity,(div_le_iff₀ (by positivity)).mpr hu⟩
      rw [Real.norm_eq_abs] at hb
      have hv : v = x := ite_eq_left h
      rw [hv,scale_entropy hx he]
      have hw : linearized c x = -(x * (log2 c + 1 / Real.log 2)) := by
        simp [linearized,large,h]; ring
      rw [hw,show ∀ a b d : ℝ, a + b - (-d + b) = a+d by intros; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ε),abs_of_nonneg hx]
      have hvv : |log2 c + 1 / Real.log 2| ≤ |log2 c| + 1 / Real.log 2 := by
        simpa [abs_of_pos hl] using
          abs_add_le (log2 c) (1 / Real.log 2)
      unfold J
      nlinarith [mul_le_mul_of_nonneg_left (hb.trans (le_abs_self M)) (sq_nonneg ε),
        mul_le_mul hu hvv (abs_nonneg _) (by positivity),show 0 ≤ 4*C / Real.log 2 * ε^2 by positivity]
    · have hh' : (x-c)^2 ≤ 2*c*defect c x := by simpa [large,h] using hh
      have hx' : x ≤ 3*c/2 := by
        nlinarith [mul_le_mul_of_nonneg_left hd hc.le]
      have hv : v = 0 := ite_eq_right h
      have hw : linearized c x =
          negPLogP c + (-log2 c - 1 / Real.log 2)*(x-c) := by
        simp [linearized,large,h,negPLogP,not_le.mpr hc,log2]; ring
      rw [hv,mul_zero,zero_mul,add_zero,hw]
      refine (negPLogP_taylor_bound hc (not_lt.mp h) hx').trans ?_
      calc
        _ ≤ (2/(c*Real.log 2)) * (2*c*(C*ε^2)) := by gcongr; exact hh'.trans (by gcongr)
        _ = (4*C/Real.log 2)*ε^2 := by field_simp; ring
        _ ≤ J*ε^2 := mul_le_mul_of_nonneg_right (by unfold J; exact le_add_of_nonneg_left (by positivity))
          (sq_nonneg ε)
  rw [add_mul]
  convert (abs_sub_le _ _ _).trans (add_le_add hbase ?_) using 1
  rw [← abs_neg]
  exact le_trans (le_of_eq (by congr 1; ring)) hsig

variable {I : Type} [Fintype I]

lemma rank_stable (c : ℝ) (d : ℕ) (hc : 0 < c) (hcd : c * d = 1)
    (x : I → ℝ) (ht : ∑ i, x i = 1)
    (hh : ∀ i, |x i - c * large c (x i)| < c / (Fintype.card I + 1)) :
    ∑ i, large c (x i) = d := by
  let r := ∑ i, large c (x i)
  have h : |1 - c * r| < c := by
    have he : (1:ℝ) - c * r = ∑ i, (x i - c * large c (x i)) := by
      rw [Finset.sum_sub_distrib, ht, ← Finset.mul_sum]
      simp [r]
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum
      fun i _ => (hh i).le).trans_lt ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  change r = d
  rw [abs_lt] at h
  rcases lt_trichotomy r d with hl | he | hg
  · have hh : (r:ℝ) + 1 ≤ d := by exact_mod_cast (Nat.succ_le_of_lt hl)
    nlinarith
  · exact he
  · have hh : (d:ℝ) + 1 ≤ r := by exact_mod_cast (Nat.succ_le_of_lt hg)
    nlinarith

lemma summed (c C : ℝ) (hc : 0 < c) (hC : 0 < C) (d : ℕ) (hcd : c * d = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i = 1) →
      (∑ i, defect c (x i)) ≤ C * ε^2 →
      |(∑ i, negPLogP (x i)) - (-log2 c + 2 * (∑ i, signal c (x i)) * log2 (1/ε))| ≤
        K * ε^2 := by
  obtain ⟨J,hJ,hbase⟩ := near_flat c C hc hC
  refine ⟨(Fintype.card I+1)*J,by positivity,?_⟩
  have ht : Tendsto (fun ε : ℝ => C * ε^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => C * ε^2) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    ht.eventually (gt_mem_nhds (by positivity : 0 < c/8)),
    ht.eventually (gt_mem_nhds (by positivity :
      0 < (c / (Fintype.card I + 1))^2 / (2*c)))] with ε he he' hd hr
  intro x hx hs hf
  have hu (i) : defect c (x i) ≤ C*ε^2 :=
    (Finset.single_le_sum (f := fun j => defect c (x j))
      (fun j _ => mul_nonneg (hx j) (sq_nonneg _)) (Finset.mem_univ i)).trans hf
  have hrank : ∑ i, large c (x i) = d := by
    refine rank_stable c d hc hcd x hs fun i => ?_
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*c)).mp ((hu i).trans_lt hr)
    have hu' := deviation hc (hx i)
    nlinarith [sq_abs (x i - c * large c (x i)),show 0 < c / (Fintype.card I + 1) by positivity]
  have hs' : ∑ i, linearized c (x i) = -log2 c := by
    simp only [linearized,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_neg_distrib,hs,← Nat.cast_sum,hrank,hcd]
    ring
  rw [← hs',Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    fun i _ => hbase (x i) ε (hx i) he (le_of_lt he') ((hu i).trans (le_of_lt hd)) (hu i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  nlinarith [show 0 ≤ J*ε^2 by positivity]

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral
