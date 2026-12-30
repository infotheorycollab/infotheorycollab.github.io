import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Cap

/-!
# The single-duplication run-length channel

Zero-based indexing: input index `r` is an input run of length `r + 1`, output index `s` an
output run of length `s + 1`.  An input run of length `n = r + 1` becomes an output run of length
`n + Bin(n, p)`, so

`W p r s = C(r + 1, s - r) p^(s - r) (1 - p)^(2 r + 1 - s)` for `r ≤ s ≤ 2 r + 1`.

Input laws are the frozen `PosIntDist` (finite mean).  The kernel-free divergence calculus
(`klt`, `kt`, `D`, Tonelli, point masses and mixtures) is reused from the geometric sticky
channel development; everything that depends on the kernel is redone here.
-/

open scoped BigOperators ENNReal
open Finset Filter Topology

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

open InfoTheory.Problems.BinaryDuplicationChannel
open InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity (klt kt D klt_tangent klt_nonneg
  klt_zero_left kt_of_pos kt_zero_left kt_self kt_eq_top eq_of_kt_eq_zero eq_of_D_eq_zero
  D_ne_top_pos D_le_of_dom ofReal_tsum_le le_D_of_ratio tonelli P_hasSum mean_hasSum one_le_mean
  GP pm mean_pm mixd mean_mixd D_self tsum_fatou klt_tendsto kt_tendsto_right PosIntDist_ext)

/-- Kernel of the single-duplication run channel (zero-based indices). -/
noncomputable def W (p : ℝ) (r s : ℕ) : ℝ :=
  if r ≤ s then ((r + 1).choose (s - r) : ℝ) * p ^ (s - r) * (1 - p) ^ (2 * r + 1 - s) else 0

variable {p : ℝ}

lemma W_zero {r s : ℕ} (h : s < r) : W p r s = 0 := by
  simp [W, not_le.2 h]

lemma W_eq {r s : ℕ} (h : r ≤ s) :
    W p r s = ((r + 1).choose (s - r) : ℝ) * p ^ (s - r) * (1 - p) ^ (2 * r + 1 - s) := by
  simp [W, h]

lemma W_zero_high {r s : ℕ} (h : 2 * r + 1 < s) : W p r s = 0 := by
  rw [W_eq (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma W_diag (r : ℕ) : W p r r = (1 - p) ^ (r + 1) := by
  rw [W_eq le_rfl]; simp [show 2 * r + 1 - r = r + 1 by omega]

lemma W_top (r : ℕ) : W p r (2 * r + 1) = p ^ (r + 1) := by
  rw [W_eq (by omega), show 2 * r + 1 - r = r + 1 by omega]; simp

lemma W_nonneg (h0 : 0 < p) (h1 : p < 1) (r s : ℕ) : 0 ≤ W p r s := by
  unfold W; split_ifs
  · have : 0 ≤ 1 - p := by linarith
    positivity
  · exact le_rfl

lemma W_pos (h0 : 0 < p) (h1 : p < 1) {r s : ℕ} (h : r ≤ s) (h' : s ≤ 2 * r + 1) :
    0 < W p r s := by
  rw [W_eq h]
  have : 0 < 1 - p := by linarith
  have : 0 < ((r + 1).choose (s - r) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  positivity

/-- Row sums over the finite window `r ≤ s ≤ 2 r + 1`. -/
lemma W_sum_window (r : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ range (2 * r + 2), W p r s * f s =
      ∑ k ∈ range (r + 1 + 1), ((r + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (r + 1 - k) * f (r + k) := by
  rw [show 2 * r + 2 = r + (r + 1 + 1) by ring, sum_range_add]
  rw [sum_eq_zero fun s hs => by rw [W_zero (by simpa using hs), zero_mul], zero_add]
  refine sum_congr rfl fun k hk => ?_
  rw [W_eq (by omega), show r + k - r = k by omega, show 2 * r + 1 - (r + k) = r + 1 - k by omega]

lemma W_hasSum_mul (r : ℕ) (f : ℕ → ℝ) :
    HasSum (fun s => W p r s * f s)
      (∑ k ∈ range (r + 1 + 1), ((r + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (r + 1 - k) * f (r + k)) := by
  rw [← W_sum_window]
  apply hasSum_sum_of_ne_finset_zero
  intro s hs
  rw [W_zero_high (by simp at hs; omega), zero_mul]

/-- Binomial weights sum to one. -/
lemma binom_sum_one (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 :=
  calc ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
      = ∑ k ∈ range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) :=
        sum_congr rfl fun k _ => by ring
    _ = (p + (1 - p)) ^ n := (add_pow _ _ _).symm
    _ = 1 := by simp

lemma W_hasSum (r : ℕ) : HasSum (W p r) 1 := by
  have h := W_hasSum_mul (p := p) r (fun _ => 1)
  simp only [mul_one] at h
  rwa [binom_sum_one (p := p) (r + 1)] at h

/-- Mean of a binomial law. -/
lemma binom_mean (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k : ℝ) = n * p := by
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_range_succ', show ((m + 1).choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (m + 1 - 0) * ((0 : ℕ) : ℝ)
      = 0 by simp, add_zero]
    have e : ∀ k ∈ range (m + 1), ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) *
        (1 - p) ^ (m + 1 - (k + 1)) * ((k + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * p * ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
      intro k _
      have hc : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * m.choose k := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
      rw [show m + 1 - (k + 1) = m - k by omega]
      linear_combination (p ^ (k + 1) * (1 - p) ^ (m - k)) * hc
    rw [sum_congr rfl e, ← mul_sum, binom_sum_one]
    push_cast; ring

/-- Output mean: an input run of length `r + 1` gives mean output length `(r + 1)(1 + p)`. -/
lemma W_mean (r : ℕ) :
    HasSum (fun s : ℕ => W p r s * ((s + 1 : ℕ) : ℝ)) (((r + 1 : ℕ) : ℝ) * (1 + p)) := by
  have h := W_hasSum_mul (p := p) r (fun s => ((s + 1 : ℕ) : ℝ))
  convert h using 1
  have hb := binom_mean (p := p) (r + 1)
  have hs := binom_sum_one (p := p) (r + 1)
  have e : ∀ k ∈ range (r + 1 + 1), ((r + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (r + 1 - k) *
      ((r + k + 1 : ℕ) : ℝ) = ((r + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (r + 1 - k) * (k : ℝ) +
      ((r + 1 : ℕ) : ℝ) * (((r + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (r + 1 - k)) := by
    intro k _; push_cast; ring
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, hb, hs]
  push_cast; ring

/-! ## Output laws and mutual information -/

/-- Output law `P W_p`. -/
noncomputable def out (p : ℝ) (P : PosIntDist) (s : ℕ) : ℝ :=
  ∑ r ∈ range (s + 1), P.pmf r * W p r s

lemma out_hasSum (p : ℝ) (P : PosIntDist) (s : ℕ) :
    HasSum (fun r => P.pmf r * W p r s) (out p P s) := by
  apply hasSum_sum_of_ne_finset_zero
  intro r hr
  rw [W_zero (by simpa using hr), mul_zero]

lemma out_nonneg (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) (s : ℕ) : 0 ≤ out p P s :=
  sum_nonneg fun r _ => mul_nonneg (P.nonneg r) (W_nonneg h0 h1 r s)

lemma le_out (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) (r s : ℕ) :
    P.pmf r * W p r s ≤ out p P s :=
  le_hasSum (out_hasSum p P s) r fun j _ => mul_nonneg (P.nonneg j) (W_nonneg h0 h1 j s)

/-- Interchange of a mixture and a sum over outputs, nonnegative case. -/
lemma mix_hasSum (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) {f : ℕ → ℝ} {F : ℕ → ℝ}
    (hf : ∀ s, 0 ≤ f s) (hF : ∀ r, HasSum (fun s => W p r s * f s) (F r)) {m : ℝ}
    (hm : HasSum (fun r => P.pmf r * F r) m) : HasSum (fun s => out p P s * f s) m :=
  tonelli (G := fun r s => P.pmf r * (W p r s * f s))
    (fun r s => mul_nonneg (P.nonneg _) (mul_nonneg (W_nonneg h0 h1 _ _) (hf _)))
    (fun r => (hF r).mul_left _)
    (fun s => by simpa [mul_assoc] using (out_hasSum p P s).mul_right (f s)) hm

lemma out_hasSum_one (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) : HasSum (out p P) 1 := by
  have := mix_hasSum h0 h1 P (f := fun _ => 1) (F := fun _ => 1) (fun _ => zero_le_one)
    (fun r => by simpa using (W_hasSum (p := p) r)) (m := 1) (by simpa using P_hasSum P)
  simpa using this

/-- Mutual information `I(R; S)` in nats, `Σ_r P(r) D(W_r ‖ P W_p)`. -/
noncomputable def info (p : ℝ) (P : PosIntDist) : ℝ≥0∞ :=
  ∑' r, ENNReal.ofReal (P.pmf r) * D (W p r) (out p P)

/-- Averaged divergence to a reference output law. -/
noncomputable def avgD (p : ℝ) (P : PosIntDist) (Q : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' r, ENNReal.ofReal (P.pmf r) * D (W p r) Q

/-- **Golden formula** (divergence chain rule): `Σ_r P(r) D(W_r‖Q) = I(P) + D(P W‖Q)`. -/
theorem golden (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) {Q : ℕ → ℝ}
    (hQ : ∀ s, 0 ≤ Q s) : avgD p P Q = info p P + D (out p P) Q := by
  unfold avgD info D
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun r s =>
    ENNReal.ofReal (P.pmf r) * kt (W p r s) (out p P s)), ← ENNReal.tsum_add]
  refine tsum_congr fun s => ?_
  have ho := out_nonneg h0 h1 P s
  have hzero : out p P s = 0 → ∀ r, P.pmf r = 0 ∨ W p r s = 0 := by
    intro h r
    have := le_out h0 h1 P r s
    rw [h] at this
    have h2 := mul_nonneg (P.nonneg r) (W_nonneg h0 h1 r s)
    exact mul_eq_zero.1 (le_antisymm this h2)
  rcases ho.eq_or_lt with ho | ho
  · have hz := hzero ho.symm
    rw [← ho]
    have e1 : ∀ r, ENNReal.ofReal (P.pmf r) * kt (W p r s) 0 = 0 := by
      intro r; rcases hz r with h | h <;> simp [h]
    have e2 : ∀ r, ENNReal.ofReal (P.pmf r) * kt (W p r s) (Q s) =
        ENNReal.ofReal (P.pmf r) * ENNReal.ofReal (Q s) := by
      intro r; rcases hz r with h | h <;> simp [h]
    simp only [e1, e2, tsum_zero, zero_add, kt_zero_left]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg P.nonneg P.summable, P.tsum_one]
    simp
  rcases (hQ s).eq_or_lt with hq | hq
  · rw [← hq, kt_eq_top ho.ne', add_top]
    obtain ⟨r, -, hr⟩ : ∃ r ∈ range (s + 1), P.pmf r * W p r s ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact ho.ne' (sum_eq_zero hcon)
    refine ENNReal.tsum_eq_top_of_eq_top ⟨r, ?_⟩
    rw [kt_eq_top (right_ne_zero_of_mul hr), ENNReal.mul_top]
    have := (P.nonneg r).lt_of_ne' (left_ne_zero_of_mul hr)
    simpa using this
  · have hterm : ∀ (v : ℝ), 0 < v → ∀ r, ENNReal.ofReal (P.pmf r) * kt (W p r s) v =
        ENNReal.ofReal (P.pmf r * klt (W p r s) v) := fun v hv r => by
      rw [kt_of_pos hv, ENNReal.ofReal_mul (P.nonneg r)]
    have hnn : ∀ (v : ℝ), 0 < v → ∀ r, 0 ≤ P.pmf r * klt (W p r s) v := fun v hv r =>
      mul_nonneg (P.nonneg r) (klt_nonneg (W_nonneg h0 h1 r s) hv)
    have hA : Summable fun r => P.pmf r * klt (W p r s) (out p P s) := by
      have : Summable fun r => P.pmf r * (W p r s * Real.log (W p r s / out p P s)) := by
        apply summable_of_ne_finset_zero (s := range (s + 1))
        intro r hr
        rw [W_zero (by simpa using hr)]; simp
      have h := (this.sub (out_hasSum p P s).summable).add (P.summable.mul_right (out p P s))
      refine h.congr fun r => ?_
      unfold klt; ring
    have hB : HasSum (fun r => P.pmf r * W p r s * Real.log (out p P s / Q s)
        + P.pmf r * (Q s - out p P s)) (klt (out p P s) (Q s)) := by
      have := ((out_hasSum p P s).mul_right (Real.log (out p P s / Q s))).add
        ((P_hasSum P).mul_right (Q s - out p P s))
      convert this using 1
      unfold klt; ring
    have hC := hA.hasSum.add hB
    have hC' : HasSum (fun r => P.pmf r * klt (W p r s) (Q s))
        ((∑' r, P.pmf r * klt (W p r s) (out p P s)) + klt (out p P s) (Q s)) := by
      refine hC.congr_fun ?_ |> fun h => h
      intro r
      unfold klt
      rcases (W_nonneg h0 h1 r s).eq_or_lt with hw | hw
      · rw [← hw]; simp; ring
      · rw [Real.log_div hw.ne' hq.ne', Real.log_div hw.ne' ho.ne', Real.log_div ho.ne' hq.ne']
        ring
    simp only [hterm _ hq, hterm _ ho]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hnn _ hq) hC'.summable,
      ← ENNReal.ofReal_tsum_of_nonneg (hnn _ ho) hA, hC'.tsum_eq, kt_of_pos hq,
      ENNReal.ofReal_add (tsum_nonneg (hnn _ ho)) (klt_nonneg ho.le hq)]

lemma info_le_avgD (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) {Q : ℕ → ℝ}
    (hQ : ∀ s, 0 ≤ Q s) : info p P ≤ avgD p P Q := by
  rw [golden h0 h1 P hQ]; exact le_self_add

/-- A linear bound on row divergences bounds the averaged divergence. -/
lemma avgD_le (P : PosIntDist) {Q : ℕ → ℝ} {c κ : ℝ}
    (hc : ∀ r : ℕ, 0 ≤ c * ((r + 1 : ℕ) : ℝ) - κ)
    (h : ∀ r : ℕ, D (W p r) Q ≤ ENNReal.ofReal (c * ((r + 1 : ℕ) : ℝ) - κ)) :
    avgD p P Q ≤ ENNReal.ofReal (c * meanRunLen P - κ) := by
  have hs : HasSum (fun r : ℕ => P.pmf r * (c * ((r + 1 : ℕ) : ℝ) - κ)) (c * meanRunLen P - κ) := by
    have := ((mean_hasSum P).mul_left c).sub ((P_hasSum P).mul_right κ)
    simp only [one_mul] at this
    refine this.congr_fun fun r => by ring
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg (P.nonneg r) (hc r))
    hs.summable]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [ENNReal.ofReal_mul (P.nonneg r)]
  exact mul_le_mul_right (h r) _

/-- Rate in nats per input bit (`κ = 0` is the binary channel). -/
noncomputable def rate (κ p : ℝ) (P : PosIntDist) : ℝ := ((info p P).toReal + κ) / meanRunLen P

/-- Capacity in nats per input bit: `c(p) = cap 0 p`. -/
noncomputable def cap (κ p : ℝ) : ℝ := sSup (Set.range (rate κ p))

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
