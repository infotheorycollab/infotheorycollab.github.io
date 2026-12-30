import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Cell

/-!
# Lemma 8 (reflected-product bound), cell form

For a cell law `P` of `(A_i, B_i)` on `{±1}²` with means `μ, ν` and covariance `c` that satisfies the
cell inequality with `0 ≤ η ≤ 1/10`, and with `|μ - ς s|, |ν - ς s| ≤ 1/10` for a sign `ς`,
`c ≤ η F(μ,ν) + 46 η²`, where
`F(μ,ν) = (1-μ²)(1-ν²)/(2μν) · (μ artanh μ + ν artanh ν)` and `artanh x = ½ log((1+x)/(1-x))`.
Also `F(s,s) = κ`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- `artanh x = ½ log((1+x)/(1-x))`. -/
noncomputable def atanhR (x : ℝ) : ℝ := Real.log ((1 + x) / (1 - x)) / 2

/-- `F(μ,ν)` of Lemma 8. -/
noncomputable def Frefl (μ ν : ℝ) : ℝ :=
  (1 - μ ^ 2) * (1 - ν ^ 2) / (2 * μ * ν) * (μ * atanhR μ + ν * atanhR ν)

/-- `F(s,s) = 4 s artanh s = κ`. -/
theorem Frefl_s : Frefl sC sC = kappaC := by
  have hs := sC_pos
  have h1 := one_sub_s_sq
  unfold Frefl atanhR kappaC
  rw [log_ratio_s, h1]
  field_simp
  ring

/-- `log(1+t) ≥ t - t²` for `|t| ≤ 3/7`. -/
lemma log_ge_sub_sq (t : ℝ) (ht : |t| ≤ 3 / 7) : t - t ^ 2 ≤ Real.log (1 + t) := by
  have hb := abs_le.mp ht
  have hlo := phi_lower t (by linarith)
  unfold phi at hlo
  have h1 : 0 < 1 + t := by linarith
  have ha : 0 ≤ |t| := abs_nonneg t
  have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  -- (1+t) log(1+t) ≥ t + t²/2 - |t|³/6 ≥ (t - t²)(1+t) = t - t³
  have key : (t - t ^ 2) * (1 + t) ≤ (1 + t) * Real.log (1 + t) := by
    have : t ^ 3 ≥ -|t| ^ 3 := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h]; nlinarith [pow_nonneg h 3]
      · rw [abs_of_neg h]; ring_nf; nlinarith
    have : t ^ 2 / 2 - |t| ^ 3 / 6 - |t| ^ 3 ≥ 0 := by
      rw [ht2]; nlinarith [pow_nonneg ha 2, pow_nonneg ha 3]
    nlinarith
  nlinarith

/-- Pointwise log identity behind the decomposition `D(Q‖P) = D(Q₁‖P₁) + D(Q₂‖P₂) - E_Q ln(1+t)`. -/
lemma log_ratio_point (μ ν c σ1 σ2 : ℝ) (h1 : 0 < 1 + μ * σ1) (h1' : 0 < 1 - μ * σ1)
    (h2 : 0 < 1 + ν * σ2) (h2' : 0 < 1 - ν * σ2)
    (hpp : 0 < (1 + μ * σ1) * (1 + ν * σ2) + c * (σ1 * σ2)) :
    Real.log (((1 - μ * σ1) * (1 - ν * σ2) / 4) /
        (((1 + μ * σ1) * (1 + ν * σ2) + c * (σ1 * σ2)) / 4))
      = Real.log ((1 - μ * σ1) / (1 + μ * σ1)) + Real.log ((1 - ν * σ2) / (1 + ν * σ2))
        - Real.log (1 + c * (σ1 * σ2) / ((1 + μ * σ1) * (1 + ν * σ2))) := by
  have hp : 0 < (1 + μ * σ1) * (1 + ν * σ2) := mul_pos h1 h2
  have ht : 0 < 1 + c * (σ1 * σ2) / ((1 + μ * σ1) * (1 + ν * σ2)) := by
    have : 1 + c * (σ1 * σ2) / ((1 + μ * σ1) * (1 + ν * σ2))
        = ((1 + μ * σ1) * (1 + ν * σ2) + c * (σ1 * σ2)) / ((1 + μ * σ1) * (1 + ν * σ2)) := by
      rw [add_div, div_self hp.ne']
    rw [this]; positivity
  have e : ((1 - μ * σ1) * (1 - ν * σ2) / 4) / (((1 + μ * σ1) * (1 + ν * σ2) + c * (σ1 * σ2)) / 4)
      = ((1 - μ * σ1) / (1 + μ * σ1)) * ((1 - ν * σ2) / (1 + ν * σ2))
        / (1 + c * (σ1 * σ2) / ((1 + μ * σ1) * (1 + ν * σ2))) := by
    field_simp
  rw [e, Real.log_div (by positivity) ht.ne', Real.log_mul (by positivity) (by positivity)]

set_option maxHeartbeats 4000000 in
/-- **Lemma 8 (cell form).** -/
theorem reflected_product (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 10) (P : Bool × Bool → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hsum : ∑ x, P x = 1) (hcell : CellIneq η P) (ς : ℝ)
    (hς : ς = 1 ∨ ς = -1) :
    let μ := ∑ x, P x * sg x.1
    let ν := ∑ x, P x * sg x.2
    let c := ∑ x, P x * (sg x.1 * sg x.2) - μ * ν
    |μ - ς * sC| ≤ 1 / 10 → |ν - ς * sC| ≤ 1 / 10 →
    c ≤ η * Frefl μ ν + 46 * η ^ 2 := by
  intro μ ν c hμs hνs
  have hcη : |c| ≤ η := residual_correlation_le η hη0 P hP hsum hcell
  have hsb := sC_bounds
  have hs4 : P (true, true) + P (true, false) + P (false, true) + P (false, false) = 1 := by
    rw [sum_bb] at hsum; exact hsum
  have hμ : μ = -P (true, true) - P (true, false) + P (false, true) + P (false, false) := by
    simp only [μ, sum_bb, sg]; simp; ring
  have hν : ν = -P (true, true) + P (true, false) - P (false, true) + P (false, false) := by
    simp only [ν, sum_bb, sg]; simp; ring
  have hcdef : c = P (true, true) - P (true, false) - P (false, true) + P (false, false) - μ * ν := by
    simp only [c, sum_bb, sg]; simp; ring
  have hpar : ∀ x, P x = ((1 + μ * sg x.1) * (1 + ν * sg x.2) + c * (sg x.1 * sg x.2)) / 4 := by
    intro x
    obtain ⟨a, b⟩ := x
    rw [hcdef, hμ, hν]
    cases a <;> cases b <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] <;>
      linear_combination (1 / 4 : ℝ) * hs4
  -- bounds on the means
  have hbd : (0.31421 ≤ μ * ς ∧ μ * ς ≤ 0.51422) ∧ (0.31421 ≤ ν * ς ∧ ν * ς ≤ 0.51422) := by
    rcases hς with h | h <;> subst h <;> rw [abs_le] at hμs hνs <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  have hς2 : ς * ς = 1 := by rcases hς with h | h <;> subst h <;> norm_num
  have hμν : 0.0987 ≤ μ * ν := by
    have : μ * ν = (μ * ς) * (ν * ς) := by linear_combination (-(μ * ν)) * hς2
    rw [this]; nlinarith [hbd.1.1, hbd.2.1]
  have hμ1 : |μ| ≤ 0.51422 := by
    have : |μ| = |μ * ς| := by rcases hς with h | h <;> subst h <;> simp
    rw [this, abs_le]; constructor <;> linarith [hbd.1.1, hbd.1.2]
  have hν1 : |ν| ≤ 0.51422 := by
    have : |ν| = |ν * ς| := by rcases hς with h | h <;> subst h <;> simp
    rw [this, abs_le]; constructor <;> linarith [hbd.2.1, hbd.2.2]
  have hμb := abs_le.mp hμ1
  have hνb := abs_le.mp hν1
  have hsgv : ∀ z : Bool, sg z = 1 ∨ sg z = -1 := by intro z; cases z <;> simp [sg]
  have hfac : ∀ (m σ : ℝ), |m| ≤ 0.51422 → (σ = 1 ∨ σ = -1) →
      0.48578 ≤ 1 + m * σ ∧ 0.48578 ≤ 1 - m * σ := by
    intro m σ hm hσ
    have := abs_le.mp hm
    rcases hσ with h | h <;> subst h <;> constructor <;> linarith
  have hpp : ∀ x : Bool × Bool, 0.2359 ≤ (1 + μ * sg x.1) * (1 + ν * sg x.2) := by
    intro x
    have h1 := (hfac μ _ hμ1 (hsgv x.1)).1
    have h2 := (hfac ν _ hν1 (hsgv x.2)).1
    nlinarith
  have hcs : ∀ x : Bool × Bool, |c * (sg x.1 * sg x.2)| ≤ η := by
    intro x
    rcases hsgv x.1 with h1 | h1 <;> rcases hsgv x.2 with h2 | h2 <;> rw [h1, h2] <;> simp <;>
      exact hcη
  -- the reflected product law `Q`
  let Q : Bool × Bool → ℝ := fun x => (1 - μ * sg x.1) * (1 - ν * sg x.2) / 4
  have hQ0 : ∀ x, 0 ≤ Q x := by
    intro x
    have h1 := (hfac μ _ hμ1 (hsgv x.1)).2
    have h2 := (hfac ν _ hν1 (hsgv x.2)).2
    show 0 ≤ (1 - μ * sg x.1) * (1 - ν * sg x.2) / 4
    have : 0 ≤ (1 - μ * sg x.1) * (1 - ν * sg x.2) := by nlinarith
    linarith
  have hQs : ∑ x, Q x = 1 := by
    rw [sum_bb]; simp only [Q, sg, Bool.false_eq_true, ↓reduceIte]; ring
  have hPpos : ∀ x, 0 < P x := by
    intro x; rw [hpar x]
    have := hpp x; have := abs_le.mp (hcs x); linarith
  have hQac : ∀ x, P x = 0 → Q x = 0 := fun x hx => absurd hx (hPpos x).ne'
  have hc := hcell Q hQ0 hQs hQac
  -- marginals
  have hm1P : ∀ a, mg1 P a = (1 + μ * sg a) / 2 := by
    intro a; simp only [mg1, sum_b, hpar, sg, Bool.false_eq_true, ↓reduceIte]; ring
  have hm2P : ∀ b, mg2 P b = (1 + ν * sg b) / 2 := by
    intro b; simp only [mg2, sum_b, hpar, sg, Bool.false_eq_true, ↓reduceIte]; ring
  have hm1Q : ∀ a, mg1 Q a = (1 - μ * sg a) / 2 := by
    intro a; simp only [mg1, sum_b, Q, sg, Bool.false_eq_true, ↓reduceIte]; ring
  have hm2Q : ∀ b, mg2 Q b = (1 - ν * sg b) / 2 := by
    intro b; simp only [mg2, sum_b, Q, sg, Bool.false_eq_true, ↓reduceIte]; ring
  set L1 := Real.log ((1 + μ) / (1 - μ)) with hL1
  set L2 := Real.log ((1 + ν) / (1 - ν)) with hL2
  have hlog_inv : ∀ m : ℝ, Real.log ((1 - m) / (1 + m)) = - Real.log ((1 + m) / (1 - m)) := by
    intro m; rw [← Real.log_inv, inv_div]
  have hhalf : ∀ u v : ℝ, (u / 2) / (v / 2) = u / v := by intro u v; field_simp
  have hD1 : klN (mg1 Q) (mg1 P) = μ * L1 := by
    unfold klN; rw [sum_b, hm1Q, hm1Q, hm1P, hm1P]
    simp only [sg, Bool.false_eq_true, ↓reduceIte, hhalf]
    rw [show 1 - μ * -1 = 1 + μ by ring, show 1 + μ * -1 = 1 - μ by ring,
      show 1 - μ * 1 = 1 - μ by ring, show 1 + μ * 1 = 1 + μ by ring, hlog_inv]
    ring
  have hD2 : klN (mg2 Q) (mg2 P) = ν * L2 := by
    unfold klN; rw [sum_b, hm2Q, hm2Q, hm2P, hm2P]
    simp only [sg, Bool.false_eq_true, ↓reduceIte, hhalf]
    rw [show 1 - ν * -1 = 1 + ν by ring, show 1 + ν * -1 = 1 - ν by ring,
      show 1 - ν * 1 = 1 - ν by ring, show 1 + ν * 1 = 1 + ν by ring, hlog_inv]
    ring
  -- the joint divergence
  let t : Bool × Bool → ℝ := fun x => c * (sg x.1 * sg x.2) / ((1 + μ * sg x.1) * (1 + ν * sg x.2))
  have hjoint : klN Q P = μ * L1 + ν * L2 - ∑ x, Q x * Real.log (1 + t x) := by
    have hpt : ∀ x, Q x * Real.log (Q x / P x) = Q x * (Real.log ((1 - μ * sg x.1) / (1 + μ * sg x.1))
        + Real.log ((1 - ν * sg x.2) / (1 + ν * sg x.2))) - Q x * Real.log (1 + t x) := by
      intro x
      have h1 := hfac μ _ hμ1 (hsgv x.1)
      have h2 := hfac ν _ hν1 (hsgv x.2)
      have hP' := hPpos x
      rw [hpar x] at hP'
      show (1 - μ * sg x.1) * (1 - ν * sg x.2) / 4 * Real.log ((1 - μ * sg x.1) * (1 - ν * sg x.2) / 4 / P x) = _
      rw [hpar x, log_ratio_point μ ν c _ _ (by linarith [h1.1]) (by linarith [h1.2])
        (by linarith [h2.1]) (by linarith [h2.2]) (by linarith)]
      ring
    unfold klN
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib]
    congr 1
    rw [sum_bb]
    simp only [Q, sg, Bool.false_eq_true, ↓reduceIte]
    rw [show 1 - μ * -1 = 1 + μ by ring, show 1 + μ * -1 = 1 - μ by ring,
      show 1 - μ * 1 = 1 - μ by ring, show 1 + μ * 1 = 1 + μ by ring,
      show 1 - ν * -1 = 1 + ν by ring, show 1 + ν * -1 = 1 - ν by ring,
      show 1 - ν * 1 = 1 - ν by ring, show 1 + ν * 1 = 1 + ν by ring, hlog_inv, hlog_inv]
    ring
  rw [hD1, hD2, hjoint] at hc
  set E := ∑ x, Q x * Real.log (1 + t x) with hE
  have hD1nn : 0 ≤ μ * L1 := by
    rcases le_or_gt 0 μ with h | h
    · apply mul_nonneg h; apply Real.log_nonneg; rw [le_div_iff₀ (by linarith)]; linarith
    · apply mul_nonneg_of_nonpos_of_nonpos h.le; apply Real.log_nonpos (by
        apply div_nonneg <;> linarith); rw [div_le_one (by linarith)]; linarith
  have hD2nn : 0 ≤ ν * L2 := by
    rcases le_or_gt 0 ν with h | h
    · apply mul_nonneg h; apply Real.log_nonneg; rw [le_div_iff₀ (by linarith)]; linarith
    · apply mul_nonneg_of_nonpos_of_nonpos h.le; apply Real.log_nonpos (by
        apply div_nonneg <;> linarith); rw [div_le_one (by linarith)]; linarith
  -- (1+η) E ≤ η (D₁ + D₂), hence E ≤ η (D₁ + D₂)
  have hE1 : E ≤ η * (μ * L1 + ν * L2) := by
    have e : (1 + η) * (μ * L1 + ν * L2 - E) = (μ * L1 + ν * L2) + η * (μ * L1 + ν * L2) - (1 + η) * E := by
      ring
    have h' : (1 + η) * E ≤ η * (μ * L1 + ν * L2) := by linarith
    rcases le_or_gt 0 E with hE | hE
    · have := mul_nonneg hη0 hE
      have e2 : (1 + η) * E = E + η * E := by ring
      linarith
    · have := mul_nonneg hη0 (add_nonneg hD1nn hD2nn)
      linarith
  -- lower bound E ≥ E_Q t - (η/0.2359)²
  have ht_small : ∀ x, |t x| ≤ η / 0.2359 := by
    intro x
    show |c * (sg x.1 * sg x.2) / ((1 + μ * sg x.1) * (1 + ν * sg x.2))| ≤ η / 0.2359
    have hp := hpp x
    have hpp0 : 0 < (1 + μ * sg x.1) * (1 + ν * sg x.2) := by linarith
    rw [abs_div, abs_of_pos hpp0, div_le_div_iff₀ hpp0 (by norm_num)]
    have := hcs x
    have h2 := mul_le_mul_of_nonneg_left hp hη0
    have h3 := mul_le_mul_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 0.2359)
    linarith
  have hE2 : ∑ x, Q x * (t x - (η / 0.2359) ^ 2) ≤ E := by
    apply Finset.sum_le_sum; intro x _
    have h37 : |t x| ≤ 3 / 7 := by
      have := ht_small x
      have : η / 0.2359 ≤ 3 / 7 := by rw [div_le_iff₀ (by norm_num)]; linarith
      linarith
    have hl := log_ge_sub_sq (t x) h37
    have ht2 : t x ^ 2 ≤ (η / 0.2359) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ht_small x) 2
    exact mul_le_mul_of_nonneg_left (by linarith) (hQ0 x)
  have hQt : ∑ x, Q x * t x = 4 * μ * ν * c / ((1 - μ ^ 2) * (1 - ν ^ 2)) := by
    have hx1 : 1 - μ ≠ 0 := by linarith
    have hx2 : 1 + μ ≠ 0 := by linarith
    have hx3 : 1 - ν ≠ 0 := by linarith
    have hx4 : 1 + ν ≠ 0 := by linarith
    have e : ∑ x, Q x * t x
        = (1 + μ) * (1 + ν) / 4 * (c / ((1 - μ) * (1 - ν)))
          + (1 + μ) * (1 - ν) / 4 * (-c / ((1 - μ) * (1 + ν)))
          + (1 - μ) * (1 + ν) / 4 * (-c / ((1 + μ) * (1 - ν)))
          + (1 - μ) * (1 - ν) / 4 * (c / ((1 + μ) * (1 + ν))) := by
      rw [sum_bb]; simp only [Q, t, sg, Bool.false_eq_true, ↓reduceIte]; ring
    rw [e]
    have hm2 : 1 - μ ^ 2 = (1 - μ) * (1 + μ) := by ring
    have hn2 : 1 - ν ^ 2 = (1 - ν) * (1 + ν) := by ring
    rw [hm2, hn2]
    field_simp
    ring
  have hEQt : ∑ x, Q x * (t x - (η / 0.2359) ^ 2)
      = 4 * μ * ν * c / ((1 - μ ^ 2) * (1 - ν ^ 2)) - (η / 0.2359) ^ 2 := by
    have : ∑ x, Q x * (t x - (η / 0.2359) ^ 2) = ∑ x, Q x * t x - (∑ x, Q x) * (η / 0.2359) ^ 2 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [this, hQt, hQs, one_mul]
  -- assemble
  have hV0 : 0 < (1 - μ ^ 2) * (1 - ν ^ 2) := by
    have : 0 < 1 - μ ^ 2 := by nlinarith
    have : 0 < 1 - ν ^ 2 := by nlinarith
    positivity
  have hV1 : (1 - μ ^ 2) * (1 - ν ^ 2) ≤ 1 := by
    have : 0 < 1 - μ ^ 2 := by nlinarith
    have : 0 < 1 - ν ^ 2 := by nlinarith
    nlinarith [sq_nonneg μ, sq_nonneg ν]
  have hmain : 4 * μ * ν * c / ((1 - μ ^ 2) * (1 - ν ^ 2))
      ≤ η * (μ * L1 + ν * L2) + (η / 0.2359) ^ 2 := by linarith
  set V := (1 - μ ^ 2) * (1 - ν ^ 2) with hVdef
  have hmn : 0 < μ * ν := by linarith
  have hc' : c ≤ (η * (μ * L1 + ν * L2) + (η / 0.2359) ^ 2) * V / (4 * (μ * ν)) := by
    rw [div_le_iff₀ hV0] at hmain
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hF : η * Frefl μ ν = η * (μ * L1 + ν * L2) * V / (4 * (μ * ν)) := by
    unfold Frefl atanhR; rw [hVdef]; field_simp; ring
  have hrem : (η / 0.2359) ^ 2 * V / (4 * (μ * ν)) ≤ 46 * η ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (η / 0.2359) ^ 2 = η ^ 2 / 0.2359 ^ 2 := by rw [div_pow]
    rw [this]
    have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
    have : η ^ 2 / 0.2359 ^ 2 * V ≤ η ^ 2 / 0.2359 ^ 2 := by
      have : 0 ≤ η ^ 2 / 0.2359 ^ 2 := by positivity
      nlinarith
    have : η ^ 2 / 0.2359 ^ 2 ≤ 46 * η ^ 2 * (4 * 0.0987) := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    nlinarith
  have : (η * (μ * L1 + ν * L2) + (η / 0.2359) ^ 2) * V / (4 * (μ * ν))
      = η * (μ * L1 + ν * L2) * V / (4 * (μ * ν)) + (η / 0.2359) ^ 2 * V / (4 * (μ * ν)) := by
    ring
  linarith

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
