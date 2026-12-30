import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Limits

/-! # The duality relation and weak duality for the Poisson problem -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-- `b_s = d_s e^{f_s}` for `s ≤ m`, `b_s = d_s` for `s > m`. -/
noncomputable def bdual (m : ℕ) (f : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s ≤ m then dd s * Real.exp (f s) else dd s

/-- `G_f = r + ∑_{s ≤ m} f_s k_s`. -/
noncomputable def Gdual (m : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  rr x + ∑ s ∈ Finset.range (m + 1), f s * kk s x

/-- The dual value `∑_{s ≤ m} d_s (1 - e^{f_s})`. -/
noncomputable def dualVal (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ s ∈ Finset.range (m + 1), dd s * (1 - Real.exp (f s))

lemma bdual_pos (m : ℕ) (f : ℕ → ℝ) (s : ℕ) : 0 < bdual m f s := by
  have := dd_pos s
  unfold bdual; split_ifs <;> positivity

/-- `H(a,d) - H(a,d e^f) = a f + d (1 - e^f)`. -/
lemma Hent_shift {a d : ℝ} (hd : 0 < d) (f : ℝ) :
    Hent a d - Hent a (d * Real.exp f) = a * f + d * (1 - Real.exp f) := by
  unfold Hent
  rcases eq_or_ne a 0 with rfl | ha
  · simp; ring
  · rw [Real.log_div ha hd.ne', Real.log_div ha (by positivity),
      Real.log_mul hd.ne' (Real.exp_ne_zero _), Real.log_exp]; ring

lemma Hent_bdual (σ : Measure ℝ) (m : ℕ) (f : ℕ → ℝ) (s : ℕ) :
    Hent (Kop σ s) (dd s) = Hent (Kop σ s) (bdual m f s) +
      (if s ∈ Finset.range (m + 1) then Kop σ s * f s + dd s * (1 - Real.exp (f s)) else 0) := by
  unfold bdual
  by_cases h : s ≤ m
  · rw [if_pos h, if_pos (Finset.mem_range.2 (by omega)), ← Hent_shift (dd_pos s)]; ring
  · rw [if_neg h, if_neg (fun hc => h (by have := Finset.mem_range.1 hc; omega)), add_zero]

lemma MemM.summable_bdual_iff {σ : Measure ℝ} (hσ : MemM σ) (m : ℕ) (f : ℕ → ℝ) :
    (Summable fun s => Hent (Kop σ s) (bdual m f s)) ↔ FF σ ≠ ⊤ := by
  rw [hσ.FF_ne_top_iff]
  have hfin : Summable fun s => (if s ∈ Finset.range (m + 1) then
      Kop σ s * f s + dd s * (1 - Real.exp (f s)) else 0) :=
    summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun s hs => if_neg hs
  constructor
  · intro h
    exact (h.add hfin).congr fun s => (Hent_bdual σ m f s).symm
  · intro h
    exact (h.sub hfin).congr fun s => by rw [Hent_bdual σ m f s]; ring

/-- **Duality relation**: for `σ ∈ 𝓜` with `F(σ) < ∞`,
`F(σ) = ∑_{s ≤ m} d_s(1-e^{f_s}) + ∑_s H(Kσ(s), b_s) + ∫ G_f dσ`. -/
theorem duality {σ : Measure ℝ} (hσ : MemM σ) (hF : FF σ ≠ ⊤) (m : ℕ) (f : ℕ → ℝ) :
    (FF σ).toReal = dualVal m f + ∑' s, Hent (Kop σ s) (bdual m f s) + ∫ x, Gdual m f x ∂σ := by
  have h1 := (hσ.summable_bdual_iff m f).2 hF
  have hfin : Summable fun s => (if s ∈ Finset.range (m + 1) then
      Kop σ s * f s + dd s * (1 - Real.exp (f s)) else 0) :=
    summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun s hs => if_neg hs
  rw [hσ.FF_toReal hF]
  simp_rw [Hent_bdual σ m f]
  rw [h1.tsum_add hfin]
  have e1 : ∑' s, (if s ∈ Finset.range (m + 1) then
      Kop σ s * f s + dd s * (1 - Real.exp (f s)) else 0) =
      ∑ s ∈ Finset.range (m + 1), Kop σ s * f s + dualVal m f := by
    rw [tsum_eq_sum (s := Finset.range (m + 1)) fun s hs => if_neg hs]
    unfold dualVal
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s hs => if_pos hs
  have e2 : ∫ x, Gdual m f x ∂σ =
      ∫ x, rr x ∂σ + ∑ s ∈ Finset.range (m + 1), Kop σ s * f s := by
    unfold Gdual
    rw [integral_add hσ.integrable_rr
      (integrable_finsetSum _ fun s _ => (hσ.integrable_kk s).const_mul (f s)),
      integral_finsetSum _ fun s _ => (hσ.integrable_kk s).const_mul (f s)]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul]; unfold Kop; ring
  rw [e1, e2]; ring

/-- **Weak duality**: if `G_f ≥ 0` on `[0,∞)` then `B ≥ ∑_{s ≤ m} d_s(1-e^{f_s})`. -/
theorem weak_duality (m : ℕ) (f : ℕ → ℝ) (hG : ∀ x : ℝ, 0 ≤ x → 0 ≤ Gdual m f x) :
    ENNReal.ofReal (dualVal m f) ≤ BB := by
  refine le_iInf fun ⟨σ, hσ⟩ => ?_
  rcases eq_or_ne (FF σ) ⊤ with hF | hF
  · simp only [hF, le_top]
  · rw [← ENNReal.ofReal_toReal hF, duality hσ hF m f]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 0 ≤ ∑' s, Hent (Kop σ s) (bdual m f s) := tsum_nonneg fun s =>
      Hent_nonneg (Kop_nonneg hσ.ae_nonneg s) (bdual_pos m f s)
    have h2 : 0 ≤ ∫ x, Gdual m f x ∂σ :=
      integral_nonneg_of_ae (hσ.ae_nonneg.mono fun x hx => hG x hx)
    linarith

/-- The duality gap controls the outputs of the minimizer: if `F(σ) = B ≤ U` and `G_f ≥ 0`, then
`∑_s H(Kσ(s), b_s) + ∫ G_f dσ ≤ U - ∑_{s ≤ m} d_s(1-e^{f_s})`. -/
theorem duality_gap {σ : Measure ℝ} (hσ : MemM σ) (hF : FF σ = BB) (m : ℕ) (f : ℕ → ℝ) {U : ℝ}
    (hU0 : 0 ≤ U) (hU : BB ≤ ENNReal.ofReal U) :
    ∑' s, Hent (Kop σ s) (bdual m f s) + ∫ x, Gdual m f x ∂σ ≤ U - dualVal m f := by
  have hfin : FF σ ≠ ⊤ := hF ▸ (hU.trans_lt ENNReal.ofReal_lt_top).ne
  have h1 := duality hσ hfin m f
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
  rw [ENNReal.toReal_ofReal hU0, ← hF] at h2
  linarith

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
