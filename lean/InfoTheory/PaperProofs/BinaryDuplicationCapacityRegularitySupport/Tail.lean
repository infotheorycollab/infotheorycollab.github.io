import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Zero

/-! # All-input tail-augmented duality bound -/

open scoped BigOperators ENNReal
open Finset Filter Topology

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

variable {p : ℝ}

lemma klt_hasSum {A B : ℕ → ℝ} (hA : ∀ s, 0 ≤ A s) (hB : ∀ s, 0 < B s) (hAB : D A B ≠ ⊤) :
    HasSum (fun s => klt (A s) (B s)) (D A B).toReal := by
  have e : D A B = ∑' s, ENNReal.ofReal (klt (A s) (B s)) :=
    tsum_congr fun s => kt_of_pos (hB s)
  have hs : Summable fun s => klt (A s) (B s) := by
    have := ENNReal.summable_toReal (e ▸ hAB)
    exact this.congr fun s => ENNReal.toReal_ofReal (klt_nonneg (hA s) (hB s))
  rw [e, ← ENNReal.ofReal_tsum_of_nonneg (fun s => klt_nonneg (hA s) (hB s)) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun s => klt_nonneg (hA s) (hB s))]
  exact hs.hasSum

/-- Bounding a divergence by the sum of a pointwise majorant. -/
lemma D_le_of_hasSum {U V g : ℕ → ℝ} {m : ℝ} (hU : ∀ s, 0 ≤ U s) (hV : ∀ s, 0 < V s)
    (h : ∀ s, klt (U s) (V s) ≤ g s) (hg : HasSum g m) : D U V ≤ ENNReal.ofReal m := by
  rw [← hg.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun s => (klt_nonneg (hU s) (hV s)).trans (h s)) hg.summable]
  exact ENNReal.tsum_le_tsum fun s => by
    rw [kt_of_pos (hV s)]; exact ENNReal.ofReal_le_ofReal (h s)

/-- Scaling the reference: `V' ≥ a V` costs at most `- log a`. -/
lemma D_mono_ref {U V V' : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hU : ∀ s, 0 ≤ U s) (hU1 : HasSum U 1)
    (hV : ∀ s, 0 < V s) (hV1 : HasSum V 1) (hV1' : HasSum V' 1) (h : ∀ s, a * V s ≤ V' s)
    {m : ℝ} (hm : 0 ≤ m) (hD : D U V ≤ ENNReal.ofReal m) :
    D U V' ≤ ENNReal.ofReal (m - Real.log a) := by
  have hfin : D U V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  have hV' : ∀ s, 0 < V' s := fun s => lt_of_lt_of_le (mul_pos ha (hV s)) (h s)
  have hs := (((klt_hasSum hU hV hfin).add (hU1.mul_right (-Real.log a))).add hV1').sub hV1
  refine (D_le_of_hasSum hU hV' (fun s => ?_) hs).trans (ENNReal.ofReal_le_ofReal ?_)
  · have h1 : Real.log a + Real.log (V s) ≤ Real.log (V' s) := by
      rw [← Real.log_mul ha.ne' (hV s).ne']
      exact Real.log_le_log (mul_pos ha (hV s)) (h s)
    unfold klt
    rcases (hU s).eq_or_lt with hu | hu
    · rw [← hu]; simp
    · rw [Real.log_div hu.ne' (hV s).ne', Real.log_div hu.ne' (hV' s).ne']
      nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]
  · have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
    rw [ENNReal.toReal_ofReal hm] at this
    linarith

/-- Geometric law started at index `R`. -/
noncomputable def GS (θ : ℝ) (R : ℕ) (h0 : 0 < θ) (h1 : θ < 1) : PosIntDist where
  pmf := fun r => if r < R then 0 else (1 - θ) * θ ^ (r - R)
  nonneg := fun r => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by linarith) (by positivity)
  summable := by
    refine (summable_nat_add_iff R).1 ?_
    refine ((summable_geometric_of_lt_one h0.le h1).mul_left (1 - θ)).congr fun n => ?_
    simp
  tsum_one := by
    have h : HasSum (fun r => if r < R then 0 else (1 - θ) * θ ^ (r - R)) 1 := by
      rw [← hasSum_nat_add_iff' R]
      have e : ∑ i ∈ range R, (if i < R then 0 else (1 - θ) * θ ^ (i - R)) = 0 :=
        sum_eq_zero fun i hi => by simp [mem_range.1 hi]
      rw [e, sub_zero]
      have := (hasSum_geometric_of_lt_one h0.le h1).mul_left (1 - θ)
      rw [mul_inv_cancel₀ (by linarith)] at this
      refine this.congr_fun fun n => by simp
    exact h.tsum_eq
  mean_summable := by
    refine (summable_nat_add_iff R).1 ?_
    have h : ‖θ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos h0]
    have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1 h).add
      ((summable_geometric_of_lt_one h0.le h1).mul_left ((R : ℝ) + 1))
    refine (h2.mul_left (1 - θ)).congr fun n => ?_
    simp only [Nat.not_lt.2 (Nat.le_add_left R n), if_false, Nat.add_sub_cancel]
    push_cast; ring

/-- Truncated log-likelihood sum of row `r`. -/
noncomputable def cutSum (p : ℝ) (P : PosIntDist) (T r : ℕ) : ℝ :=
  ∑ s ∈ range T, W p r s * Real.log (W p r s / out p P s)

/-- Row-divergence upper bound from a finite output window. -/
noncomputable def Dbar (p : ℝ) (P : PosIntDist) (T r : ℕ) : ℝ :=
  cutSum p P T r + -Real.log (P.pmf 0 * (1 - p)) * (1 - ∑ s ∈ range T, W p r s) +
    -Real.log p * ((((r + 1 : ℕ) : ℝ) / (1 - p) - ∑ s ∈ range T, ((s + 1 : ℕ) : ℝ) * W p r s) -
      (1 - ∑ s ∈ range T, W p r s))

lemma D_le_Dbar (h0 : 0 < p) (h1 : p < 1) {P : PosIntDist} (hP : 0 < P.pmf 0) (T r : ℕ) :
    D (W p r) (out p P) ≤ ENNReal.ofReal (Dbar p P T r) := by
  have hq : 0 < 1 - p := by linarith
  set A := -Real.log (P.pmf 0 * (1 - p)) with hA
  set B := -Real.log p with hB
  have hV0 : ∀ s, P.pmf 0 * (1 - p) * p ^ s ≤ out p P s := fun s => by
    have := le_out h0 h1 P 0 s
    rwa [W_eq (Nat.zero_le s), Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one,
      Nat.sub_zero, ← mul_assoc] at this
  have hV : ∀ s, 0 < out p P s := fun s => lt_of_lt_of_le (by positivity) (hV0 s)
  have hg : HasSum (fun s : ℕ => (W p r s * ((s + 1 : ℕ) : ℝ) * B + W p r s * (A - B) - W p r s +
      out p P s) + if s ∈ range T then W p r s * Real.log (W p r s / out p P s) -
        W p r s * (A + s * B) else 0)
      ((((r + 1 : ℕ) : ℝ) / (1 - p) * B + 1 * (A - B) - 1 + 1) +
        ∑ s ∈ range T, (W p r s * Real.log (W p r s / out p P s) - W p r s * (A + s * B))) := by
    refine ((((W_mean h0 h1 r).mul_right B).add ((W_hasSum h0 h1 r).mul_right (A - B))).sub
      (W_hasSum h0 h1 r)).add (out_hasSum_one h0 h1 P) |>.add ?_
    have : HasSum (fun s => if s ∈ range T then W p r s * Real.log (W p r s / out p P s) -
        W p r s * (A + s * B) else 0) (∑ s ∈ range T, if s ∈ range T then
        W p r s * Real.log (W p r s / out p P s) - W p r s * (A + s * B) else 0) :=
      hasSum_sum_of_ne_finset_zero fun s hs => by simp [hs]
    rwa [sum_congr rfl fun s hs => if_pos hs] at this
  refine (D_le_of_hasSum (W_nonneg h0 h1 r) hV (fun s => ?_) hg).trans (le_of_eq ?_)
  · have hw := W_nonneg h0 h1 r s
    by_cases hs : s ∈ range T
    · rw [if_pos hs]; unfold klt; push_cast; linarith
    · rw [if_neg hs]
      have h2 : W p r s * Real.log (W p r s / out p P s) ≤ W p r s * (A + s * B) := by
        rcases hw.eq_or_lt with h | h
        · rw [← h]; simp
        · apply mul_le_mul_of_nonneg_left _ hw
          have h3 : Real.log (W p r s) ≤ 0 := Real.log_nonpos hw
            (InfoTheory.Known.Certificates.BinaryDuplicationChannel.dupRunTrans_le_one h0.le h1 r s)
          have h4 := Real.log_le_log (by positivity) (hV0 s)
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h4
          rw [Real.log_div h.ne' (hV s).ne', hA, hB]
          linarith
      unfold klt; push_cast; linarith
  · congr 1
    unfold Dbar cutSum
    rw [sum_sub_distrib]
    have e1 : ∑ s ∈ range T, W p r s * (A + s * B) = (A - B) * ∑ s ∈ range T, W p r s +
        B * ∑ s ∈ range T, ((s + 1 : ℕ) : ℝ) * W p r s := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by push_cast; ring
    rw [e1]; ring

/-- **Tail duality, upper bound.** -/
theorem tail_duality_upper (h0 : 0 < p) (h1 : p < 1) {P₀ : PosIntDist} (hP : 0 < P₀.pmf 0)
    (R₁ T : ℕ) {U₀ : ℝ} (hU : 0 < U₀) (hrow : ∀ r < R₁, Dbar p P₀ T r ≤ ((r + 1 : ℕ) : ℝ) * U₀)
    (hε : Real.exp (-(U₀ * ((R₁ + 1 : ℕ) : ℝ))) / (1 - Real.exp (-U₀)) < 1) :
    cap 0 p ≤ U₀ + Real.log
      (1 / (1 - Real.exp (-(U₀ * ((R₁ + 1 : ℕ) : ℝ))) / (1 - Real.exp (-U₀)))) := by
  set θ := Real.exp (-U₀) with hθ
  have t0 : 0 < θ := Real.exp_pos _
  have t1 : θ < 1 := by rw [hθ, Real.exp_lt_one_iff]; linarith
  set ε := Real.exp (-(U₀ * ((R₁ + 1 : ℕ) : ℝ))) / (1 - θ) with hεd
  have hθ1 : 0 < 1 - θ := by linarith
  have hε0 : 0 < ε := by positivity
  have hε1 : 0 < 1 - ε := by linarith
  have hlog : 0 ≤ -Real.log (1 - ε) := by
    have := Real.log_nonpos hε1.le (by linarith); linarith
  rw [one_div, Real.log_inv]
  set P := mixd P₀ (GS θ R₁ t0 t1) ε hε0.le hε.le
  have hV : ∀ s, 0 < out p P₀ s := fun s =>
    lt_of_lt_of_le (mul_pos hP (W_pos h0 h1 (Nat.zero_le s))) (le_out h0 h1 P₀ 0 s)
  refine cap_le_of_dual h0 h1 (out_nonneg h0 h1 P) (fun r => by
    have := mul_nonneg (add_nonneg hU.le hlog) (Nat.cast_nonneg (α := ℝ) (r + 1))
    linarith) fun r => ?_
  have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
  by_cases hr : r < R₁
  · have hd := (D_le_Dbar h0 h1 hP T r).trans (ENNReal.ofReal_le_ofReal (hrow r hr))
    refine (D_mono_ref hε1 (W_nonneg h0 h1 r) (W_hasSum h0 h1 r) hV (out_hasSum_one h0 h1 P₀)
      (out_hasSum_one h0 h1 P) (fun s => ?_) (by positivity) hd).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [out_mixd]
      linarith [mul_nonneg hε0.le (out_nonneg h0 h1 (GS θ R₁ t0 t1) s)]
    · nlinarith
  · have hPr : 0 < ε * ((1 - θ) * θ ^ (r - R₁)) := by positivity
    refine (D_le_of_dom hPr (W_nonneg h0 h1 r) (W_hasSum h0 h1 r) (out_nonneg h0 h1 P)
      (out_hasSum_one h0 h1 P) (fun s => ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
    · have h2 := le_out h0 h1 (GS θ R₁ t0 t1) r s
      have h3 : (GS θ R₁ t0 t1).pmf r = (1 - θ) * θ ^ (r - R₁) := by simp [GS, hr]
      rw [h3] at h2
      rw [out_mixd]
      have := mul_nonneg hε1.le (out_nonneg h0 h1 P₀ s)
      nlinarith [mul_le_mul_of_nonneg_left h2 hε0.le]
    · have e : ε * ((1 - θ) * θ ^ (r - R₁)) = Real.exp (-(U₀ * ((r + 1 : ℕ) : ℝ))) := by
        rw [hεd, hθ, ← Real.exp_nat_mul, ← mul_assoc, div_mul_cancel₀ _ (hθ ▸ hθ1.ne'),
          ← Real.exp_add]
        congr 1
        rw [Nat.cast_sub (not_lt.1 hr)]; push_cast; ring
      rw [e, Real.log_exp]
      nlinarith

/-- **Tail duality, lower bound** from a finite output window. -/
theorem tail_duality_lower (h0 : 0 < p) (h1 : p < 1) {P₀ : PosIntDist} (hP : 0 < P₀.pmf 0)
    {R₁ : ℕ} (hsupp : ∀ r, R₁ ≤ r → P₀.pmf r = 0) (T : ℕ) :
    (∑ r ∈ range R₁, P₀.pmf r * cutSum p P₀ T r) / meanRunLen P₀ ≤ rate 0 p P₀ := by
  have hV : ∀ s, 0 < out p P₀ s := fun s =>
    lt_of_lt_of_le (mul_pos hP (W_pos h0 h1 (Nat.zero_le s))) (le_out h0 h1 P₀ 0 s)
  have hfin : ∀ r, P₀.pmf r ≠ 0 → D (W p r) (out p P₀) ≠ ⊤ := by
    intro r hr ht
    refine info_ne_top h0 h1 P₀ (ENNReal.tsum_eq_top_of_eq_top ⟨r, ?_⟩)
    rw [ht, ENNReal.mul_top]
    simpa using (P₀.nonneg r).lt_of_ne' hr
  -- the information is the sum over outputs of nonnegative contributions
  have hI : info p P₀ = ∑' s, ENNReal.ofReal
      (∑ r ∈ range R₁, P₀.pmf r * (W p r s * Real.log (W p r s / out p P₀ s))) ∧
      ∀ s, 0 ≤ ∑ r ∈ range R₁, P₀.pmf r * (W p r s * Real.log (W p r s / out p P₀ s)) := by
    have hsum1 : ∑ r ∈ range R₁, P₀.pmf r = 1 := by
      rw [← P₀.tsum_one, tsum_eq_sum (s := range R₁) fun r hr => hsupp r (by simpa using hr)]
    have hsumo : ∀ s, ∑ r ∈ range R₁, P₀.pmf r * W p r s = out p P₀ s := fun s => by
      rw [← (out_hasSum p P₀ s).tsum_eq, tsum_eq_sum (s := range R₁) fun r hr => by
        rw [hsupp r (by simpa using hr), zero_mul]]
    have e : ∀ s, ∑ r ∈ range R₁, P₀.pmf r * (W p r s * Real.log (W p r s / out p P₀ s)) =
        ∑ r ∈ range R₁, P₀.pmf r * klt (W p r s) (out p P₀ s) := by
      intro s
      have : ∑ r ∈ range R₁, P₀.pmf r * klt (W p r s) (out p P₀ s) =
          ∑ r ∈ range R₁, P₀.pmf r * (W p r s * Real.log (W p r s / out p P₀ s)) -
          ∑ r ∈ range R₁, P₀.pmf r * W p r s + (∑ r ∈ range R₁, P₀.pmf r) * out p P₀ s := by
        rw [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun r _ => by unfold klt; ring
      rw [this, hsumo, hsum1]; ring
    have hnn : ∀ s, ∀ r ∈ range R₁, 0 ≤ P₀.pmf r * klt (W p r s) (out p P₀ s) := fun s r _ =>
      mul_nonneg (P₀.nonneg r) (klt_nonneg (W_nonneg h0 h1 r s) (hV s))
    refine ⟨?_, fun s => by rw [e s]; exact sum_nonneg (hnn s)⟩
    unfold info D
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun s => ?_
    rw [e s, ENNReal.ofReal_sum_of_nonneg (hnn s), tsum_eq_sum (s := range R₁) fun r hr => by
      rw [hsupp r (by simpa using hr)]; simp]
    exact sum_congr rfl fun r _ => by rw [kt_of_pos (hV s), ENNReal.ofReal_mul (P₀.nonneg r)]
  have hle : ENNReal.ofReal (∑ r ∈ range R₁, P₀.pmf r * cutSum p P₀ T r) ≤ info p P₀ := by
    have : ∑ r ∈ range R₁, P₀.pmf r * cutSum p P₀ T r = ∑ s ∈ range T,
        ∑ r ∈ range R₁, P₀.pmf r * (W p r s * Real.log (W p r s / out p P₀ s)) := by
      unfold cutSum; simp_rw [mul_sum]; exact sum_comm
    rw [this, ENNReal.ofReal_sum_of_nonneg fun s _ => hI.2 s, hI.1]
    exact ENNReal.sum_le_tsum _
  have := (ENNReal.ofReal_le_iff_le_toReal (info_ne_top h0 h1 P₀)).1 hle
  unfold rate
  have hm := mean_pos P₀
  rw [add_zero]
  gcongr

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
