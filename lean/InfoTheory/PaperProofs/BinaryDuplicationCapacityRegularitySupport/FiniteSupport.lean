import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Attain

/-! # Finite-support input laws suffice -/

open scoped BigOperators ENNReal
open Finset Filter Topology

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

variable {p : ℝ}

/-- Mass of `P` beyond index `n`. -/
noncomputable def tailm (P : PosIntDist) (n : ℕ) : ℝ := 1 - ∑ r ∈ range (n + 1), P.pmf r

lemma tailm_nonneg (P : PosIntDist) (n : ℕ) : 0 ≤ tailm P n := by
  have := P.summable.sum_le_tsum (range (n + 1)) fun r _ => P.nonneg r
  rw [P.tsum_one] at this
  unfold tailm; linarith

lemma tailm_tendsto (P : PosIntDist) : Tendsto (tailm P) atTop (𝓝 0) := by
  have h := ((P_hasSum P).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_sub 1
  rw [sub_self] at h; exact h

/-- Truncated masses, before the tail mass is moved to run length one. -/
noncomputable def cut (P : PosIntDist) (n r : ℕ) : ℝ := if r ∈ range (n + 1) then P.pmf r else 0

lemma cut_hasSum (P : PosIntDist) (n : ℕ) :
    HasSum (cut P n) (∑ r ∈ range (n + 1), P.pmf r) := by
  have h : HasSum (cut P n) (∑ r ∈ range (n + 1), cut P n r) :=
    hasSum_sum_of_ne_finset_zero fun r hr => if_neg hr
  have e : ∑ r ∈ range (n + 1), cut P n r = ∑ r ∈ range (n + 1), P.pmf r :=
    sum_congr rfl fun r hr => if_pos hr
  rwa [e] at h

/-- Truncation at index `n`, with the tail mass moved to run length one. -/
noncomputable def trunc (P : PosIntDist) (n : ℕ) : PosIntDist where
  pmf := fun r => cut P n r + if r = 0 then tailm P n else 0
  nonneg := fun r => by
    have h1 := P.nonneg r
    have h2 := tailm_nonneg P n
    unfold cut; split_ifs <;> linarith
  summable := (cut_hasSum P n).summable.add (hasSum_ite_eq 0 (tailm P n)).summable
  tsum_one := by
    have h2 := ((cut_hasSum P n).add (hasSum_ite_eq 0 (tailm P n))).tsum_eq
    rw [h2]; unfold tailm; ring
  mean_summable := by
    apply summable_of_ne_finset_zero (s := range (n + 1))
    intro r hr
    have h0 : r ≠ 0 := by rintro rfl; simp at hr
    simp [cut, hr, h0]

lemma trunc_support (P : PosIntDist) (n : ℕ) : (Function.support (trunc P n).pmf).Finite := by
  refine (range (n + 1)).finite_toSet.subset fun r hr => ?_
  by_contra h
  have h' : r ∉ range (n + 1) := h
  have h0 : r ≠ 0 := by rintro rfl; simp at h'
  refine hr ?_
  simp only [trunc, cut, h', h0, if_false, add_zero]

lemma trunc_tendsto (P : PosIntDist) (r : ℕ) :
    Tendsto (fun n => (trunc P n).pmf r) atTop (𝓝 (P.pmf r)) := by
  have h1 : Tendsto (fun n => cut P n r) atTop (𝓝 (P.pmf r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop r] with n hn
    have : r ∈ range (n + 1) := by rw [mem_range]; omega
    simp [cut, this]
  have h2 : Tendsto (fun n => if r = 0 then tailm P n else 0) atTop (𝓝 0) := by
    split_ifs
    · exact tailm_tendsto P
    · exact tendsto_const_nhds
  have h3 := h1.add h2
  rw [add_zero] at h3; exact h3

/-- Moving mass to run length one does not increase the mean. -/
lemma trunc_mean_le (P : PosIntDist) (n : ℕ) : meanRunLen (trunc P n) ≤ meanRunLen P := by
  have hc := cut_hasSum P n
  have h1 : HasSum (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * P.pmf r - (P.pmf r - cut P n r) +
      if r = 0 then tailm P n else 0)
      (meanRunLen P - (1 - ∑ r ∈ range (n + 1), P.pmf r) + tailm P n) :=
    ((mean_hasSum P).sub ((P_hasSum P).sub hc)).add (hasSum_ite_eq 0 (tailm P n))
  have e : meanRunLen P - (1 - ∑ r ∈ range (n + 1), P.pmf r) + tailm P n = meanRunLen P := by
    unfold tailm; ring
  rw [e] at h1
  refine hasSum_le (fun r => ?_) (mean_hasSum (trunc P n)) h1
  have hP := P.nonneg r
  have h2 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
  simp only [trunc]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [cut]
  · rw [if_neg hr.ne']
    unfold cut
    split_ifs
    · simp
    · simp only [add_zero, mul_zero, sub_zero]; nlinarith

/-- Fatou's lemma for series over an arbitrary index type. -/
lemma tsum_fatou' {ι : Type*} {f : ℕ → ι → ℝ≥0∞} {g : ι → ℝ≥0∞} {b : ℝ≥0∞}
    (hf : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) (ha : ∀ n, ∑' i, f n i ≤ b) :
    ∑' i, g i ≤ b := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  exact le_of_tendsto (tendsto_finsetSum F fun i _ => hf i)
    (Eventually.of_forall fun n => (ENNReal.sum_le_tsum F).trans (ha n))

/-- Lower semicontinuity of the information under pointwise convergence of the input laws. -/
theorem info_lsc (h0 : 0 < p) (h1 : p < 1) {P : PosIntDist} {R : ℕ → PosIntDist} {b : ℝ≥0∞}
    (hR : ∀ r, Tendsto (fun n => (R n).pmf r) atTop (𝓝 (P.pmf r))) (hb : ∀ n, info p (R n) ≤ b) :
    info p P ≤ b := by
  have hout : ∀ s, Tendsto (fun n => out p (R n) s) atTop (𝓝 (out p P s)) := fun s =>
    tendsto_finsetSum _ fun r _ => (hR r).mul_const _
  have e : ∀ P' : PosIntDist, info p P' =
      ∑' x : ℕ × ℕ, ENNReal.ofReal (P'.pmf x.1) * kt (W p x.1 x.2) (out p P' x.2) := by
    intro P'
    rw [ENNReal.tsum_prod', info]
    exact tsum_congr fun r => by
      simp only [D, ENNReal.tsum_mul_left]
  rw [e P]
  refine tsum_fatou' (f := fun n x => if P.pmf x.1 = 0 then 0 else
    ENNReal.ofReal ((R n).pmf x.1) * kt (W p x.1 x.2) (out p (R n) x.2)) (fun x => ?_) fun n => ?_
  · by_cases hx : P.pmf x.1 = 0
    · simp [hx]
    · simp only [hx, if_false]
      have hx0 : 0 < P.pmf x.1 := (P.nonneg _).lt_of_ne' hx
      refine ENNReal.Tendsto.mul ((ENNReal.continuous_ofReal.tendsto _).comp (hR x.1))
        (Or.inl (by simpa using hx0))
        (kt_tendsto_right (W_nonneg h0 h1 _ _) (out_nonneg h0 h1 P _)
          (fun n => out_nonneg h0 h1 (R n) _) (hout x.2)) (Or.inr ENNReal.ofReal_ne_top)
  · refine le_trans ?_ (hb n)
    rw [e (R n)]
    refine ENNReal.tsum_le_tsum fun x => ?_
    split_ifs
    · exact zero_le'
    · exact le_rfl

/-- **The supremum over finitely supported input laws is the capacity.** -/
theorem cap_finite_support (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    cap κ p = sSup {x | ∃ P : PosIntDist, (Function.support P.pmf).Finite ∧ x = rate κ p P} := by
  set c := sSup {x | ∃ P : PosIntDist, (Function.support P.pmf).Finite ∧ x = rate κ p P} with hc
  have hbdd : BddAbove {x | ∃ P : PosIntDist, (Function.support P.pmf).Finite ∧ x = rate κ p P} :=
    ⟨cap κ p, by rintro _ ⟨P, -, rfl⟩; exact rate_le_cap h0 h1 κ P⟩
  have hpm : (Function.support (pm 0).pmf).Finite :=
    (Set.finite_singleton 0).subset fun r hr => by
      by_contra h; exact hr (by simp [pm, show r ≠ 0 from h])
  have hκc : κ ≤ c := by
    refine le_trans ?_ (le_csSup hbdd ⟨pm 0, hpm, rfl⟩)
    rw [rate, mean_pm]; simp
  refine le_antisymm (csSup_le ⟨_, pm 0, rfl⟩ ?_)
    (csSup_le ⟨_, pm 0, hpm, rfl⟩ (by rintro _ ⟨P, -, rfl⟩; exact rate_le_cap h0 h1 κ P))
  rintro _ ⟨P, rfl⟩
  have hn : 0 ≤ c * meanRunLen P - κ := by nlinarith [one_le_mean P]
  have key : info p P ≤ ENNReal.ofReal (c * meanRunLen P - κ) := by
    refine info_lsc h0 h1 (trunc_tendsto P) fun n => ?_
    have h2 := le_csSup hbdd ⟨trunc P n, trunc_support P n, rfl⟩
    rw [rate, div_le_iff₀ (mean_pos _)] at h2
    have h3 := mul_le_mul_of_nonneg_left (trunc_mean_le P n) (hκ.trans hκc)
    rw [← ENNReal.ofReal_toReal (info_ne_top h0 h1 (trunc P n))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h4 := ENNReal.toReal_le_of_le_ofReal hn key
  rw [rate, div_le_iff₀ (mean_pos P)]; linarith

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
