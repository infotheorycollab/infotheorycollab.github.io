import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiFaceStability

/-! Theorem 1, Step 4. Quantitative averaging of the projection surplus
on the retained pairs near the optimal face. -/

open InfoTheory Finset Real Filter
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {K M n : ℕ} [NeZero K] [NeZero M]

theorem multiProjection_excess (enc : Fin K → Fin M → Fin n → Option I)
    (a : Fin K × Fin M → ℝ) (bad : Fin K × Fin M → Prop) [DecidablePred bad]
    {s q A e : ℝ} (hs : 0 ≤ s) (hq : 0 < q) (hA : 0 ≤ A) (he : 0 ≤ e)
    (ha : ∀ p, 0 ≤ a p)
    (hlo : ∀ p : Fin K × Fin M, p.2 ∈ multiRetained (enc p.1) → s - A/q ≤ a p)
    (hhi : ∀ p : Fin K × Fin M, p.2 ∈ multiRetained (enc p.1) → ¬bad p → s + e/q ≤ a p) :
    let W : ProbDist (Fin K × Fin M) := ProbDist.uniform
    e ≤ q * (finiteMean W a - s) + (q*s+e) / ((n:ℝ)+1)^2 +
      (A+e) * (∑ p, if bad p then W.pmf p else 0) := by
  intro W
  let b := fun p : Fin K × Fin M => if p.2 ∈ multiRetained (enc p.1) then 0 else W.pmf p
  let c := fun p => if bad p then W.pmf p else 0
  have h (p) : W.pmf p * e ≤ q * (W.pmf p * a p - W.pmf p * s) +
      (q*s+e)*b p + (A+e)*c p := by
    have hc : 0 ≤ c p := by unfold c; split <;> first | exact W.nonneg _ | exact le_rfl
    by_cases hr : p.2 ∈ multiRetained (enc p.1)
    · by_cases hb : bad p
      · have hl : (s - a p)*q ≤ A := (le_div_iff₀ hq).mp (by linarith [hlo p hr])
        simp only [b,c,ite_eq_left hr,ite_eq_left hb]
        linarith only [mul_le_mul_of_nonneg_left hl (W.nonneg p)]
      · have hh : e ≤ (a p - s)*q := (div_le_iff₀ hq).mp (by linarith [hhi p hr hb])
        simp only [b,c,ite_eq_left hr,ite_eq_right hb]
        linarith only [mul_le_mul_of_nonneg_left hh (W.nonneg p)]
    · simp only [b,ite_eq_right hr]
      linarith only [mul_nonneg (add_nonneg hA he) hc,
        mul_nonneg hq.le (mul_nonneg (W.nonneg p) (ha p))]
  have hsum := sum_le_sum (s := univ) fun p _ => h p
  rw [← sum_mul,W.sum_one,one_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← mul_sum,sum_sub_distrib,← sum_mul,W.sum_one,one_mul] at hsum
  have hb : ∑ p, b p ≤ 1 / ((n:ℝ)+1)^2 := multiRetained_exception enc
  exact hsum.trans (add_le_add (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ q*s+e)).trans_eq (by ring))) le_rfl)

private theorem quarter_sq (n : ℕ) :
    ((n:ℝ)^(1/4:ℝ))^2 = √(n:ℝ) := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),Real.sqrt_eq_rpow]
  norm_num

theorem multiProjection_no_excess {s A B e : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A)
    (he : 0 < e) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {M K : ℕ → ℕ} [∀ j, NeZero (M j)] [∀ j, NeZero (K j)]
    (enc : ∀ j, Fin (K j) → Fin (M j) → Fin (n j) → Option I)
    (a : ∀ j, Fin (K j) × Fin (M j) → ℝ)
    (bad : ∀ j, Fin (K j) × Fin (M j) → Prop) [∀ j, DecidablePred (bad j)]
    (hbad : Tendsto (fun j => ∑ p, if bad j p then
      (ProbDist.uniform : ProbDist (Fin (K j) × Fin (M j))).pmf p else 0) atTop (𝓝 0))
    (ha : ∀ᶠ j in atTop, ∀ p, 0 ≤ a j p)
    (hmean : ∀ᶠ j in atTop, finiteMean ProbDist.uniform (a j) ≤ s + B/√(n j:ℝ))
    (hlo : ∀ᶠ j in atTop, ∀ p : Fin (K j) × Fin (M j), p.2 ∈ multiRetained (enc j p.1) →
      s - A/(n j:ℝ)^(1/4:ℝ) ≤ a j p)
    (hhi : ∀ᶠ j in atTop, ∀ p : Fin (K j) × Fin (M j), p.2 ∈ multiRetained (enc j p.1) → ¬bad j p →
      s + e/(n j:ℝ)^(1/4:ℝ) ≤ a j p) : False := by
  let q := fun j => (n j:ℝ)^(1/4:ℝ)
  have h : Tendsto (fun j => (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hq : Tendsto q atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp h
  have h1 := (tendsto_const_nhds (x := B)).div_atTop hq
  have h2 := (tendsto_const_nhds (x := s+e)).div_atTop (tendsto_atTop_add_const_right _ 1 h)
  have ht := (h1.add h2).add (hbad.const_mul (A+e))
  rw [mul_zero,add_zero,add_zero] at ht
  apply he.not_ge
  refine ge_of_tendsto ht ?_
  filter_upwards [ha,hmean,hlo,hhi,hq.eventually (eventually_ge_atTop 1)] with j h0 hm hl hh hqj
  have hp : 0 < q j := zero_lt_one.trans_le hqj
  have hq' : (q j)^2 = √(n j:ℝ) := quarter_sq _
  have ht' : (q j)^4 = (n j:ℝ) := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,hq',Real.sq_sqrt (Nat.cast_nonneg _)]
  have hle : q j ≤ (n j:ℝ) := by
    rw [← ht']
    exact le_self_pow₀ hqj (by decide)
  refine (multiProjection_excess (enc j) (a j) (bad j) hs hp hA he.le h0 hl hh).trans
    (add_le_add (add_le_add ?_ ?_) le_rfl)
  · have h' := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hm) hp.le
    refine h'.trans_eq ?_
    rw [← hq']
    field_simp
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : q j*s+e ≤ (s+e)*((n j:ℝ)+1) := by
      nlinarith only [mul_le_mul_of_nonneg_right hle hs,hs,mul_nonneg he.le (Nat.cast_nonneg (n j))]
    exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (n j:ℝ)+1)).trans_eq (by ring)

end

open Lean in
run_cmd do
  for decl in [``multiProjection_excess, ``quarter_sq, ``multiProjection_no_excess] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
