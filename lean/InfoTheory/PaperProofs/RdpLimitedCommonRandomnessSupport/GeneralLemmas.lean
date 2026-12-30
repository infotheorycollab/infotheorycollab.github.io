import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.CitedInputs
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianCore
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.DiscreteCore

/-!
# General-Alphabet Lemmas 1, 2, and 3

The following results are conditional on the stated external KL and soft-covering inputs.
1. **Lemma 1 (`lem:sl-kl`, general alphabets)** (`lem_sl_kl_general`):
   From the cited general-alphabet KL chain rule & superadditivity (`CitedKLChainRule`), proves
   both single-letterization inequalities for any measurable alphabet `Z` and reference product
   measure `P_X^{⊗n}`:
   - `I(Z_T; V, T) + D_KL(P_{Z_T} ‖ P_X) ≤ (1/n) (I(Z^n; V) + D_KL(P_{Z^n} ‖ P_X^{⊗n}))`
   - `D_KL(P_{Z_T} ‖ P_X) ≤ (1/n) D_KL(P_{Z^n} ‖ P_X^{⊗n})`.
2. **Lemma 2 (`lem:gauss-mmse`, countable `A` + joint law + variance decomposition)**
   (`lem_gauss_mmse_countable`):
   Given a countable discrete random variable `A : ℕ` with pmf `p : ℕ → ℝ` (`∑' a, p a = 1`)
   jointly distributed with `W ~ N(0, λ I_n)` (`λ > 0`, `n > 0`) via conditional densities
   `f : ℕ → Density n`, proves directly:
   - the exact orthogonal variance decomposition
     `∑' a, p a * ((1/n) ∑_i μ_{a,i}²) + ∑' a, p a * v_a = λ`,
   - `v_avg ≥ λ · 2^(-2 I(W; A) / n)`, and
   - `∑' a, p a * ((1/n) ∑_i μ_{a,i}²) ≤ λ · (1 - 2^(-2 I(W; A) / n))`.
3. **Lemma 3 (`lem:tv-sc`, general alphabets)** (`lem_tv_sc_general`):
   General-alphabet TV soft-covering bound from `CitedCuffSoftCovering` (Cuff 2013, Thm. VII.1),
   paired with the unconditional finite-alphabet proof `tv_soft_covering_finite`.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

/-! ### 1. Lemma 1 (`lem:sl-kl`): General-Alphabet Single-Letterization of KL -/

/-- **Lemma 1 (`lem:sl-kl`, general measurable alphabets):**
For any measurable alphabet `Z`, reference probability measure `PX`, finite discrete auxiliary `V`
with law `PV`, conditional laws `Q_cond`, mixture `Q_Zn`, and uniform time-sharing `Q_ZT`
satisfying the cited KL chain rule and superadditivity (`CitedKLChainRule`):
1. `I(Z_T; V, T) + D_KL(Q_{Z_T} ‖ PX) ≤ (1/n) (I(Z^n; V) + D_KL(Q_{Z^n} ‖ PX^{⊗n}))`,
2. `D_KL(Q_{Z_T} ‖ PX) ≤ (1/n) D_KL(Q_{Z^n} ‖ PX^{⊗n})`. -/
theorem lem_sl_kl_general {Z V : Type*} [MeasurableSpace Z] [Fintype V]
    {n : ℕ} (hn : 0 < n) (PX : Measure Z) [IsProbabilityMeasure PX]
    (PV : ProbDist V) (Q_cond : V → Measure (Fin n → Z))
    (Q_Zn : Measure (Fin n → Z)) (Q_ZT : Measure Z)
    (IZnV IZT_VT : ℝ)
    (hKL : CitedKLChainRule n PX PV Q_cond Q_Zn Q_ZT IZnV IZT_VT) :
    (IZT_VT : EReal) + klDivBits Q_ZT PX ≤
      ((1 / (n : ℝ) : ℝ) : EReal) *
        ((IZnV : EReal) + klDivBits Q_Zn (GeneralCode.iidMeasure PX n)) ∧
    klDivBits Q_ZT PX ≤
      ((1 / (n : ℝ) : ℝ) : EReal) *
        klDivBits Q_Zn (GeneralCode.iidMeasure PX n) := by
  have hn_inv_nn : (0 : EReal) ≤ ((1 / (n : ℝ) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by positivity)
  constructor
  · rw [← hKL.chain_T, ← hKL.chain_n]
    refine mul_le_mul_of_nonneg_left ?_ hn_inv_nn
    refine Finset.sum_le_sum fun v _ => ?_
    exact mul_le_mul_of_nonneg_left (hKL.superadd_cond v)
      (EReal.coe_le_coe_iff.mpr (PV.nonneg v))
  · exact hKL.convex_T.trans (mul_le_mul_of_nonneg_left hKL.superadd_marg hn_inv_nn)

section CountableKL

variable {Z V : Type*} [MeasurableSpace Z] [Countable V] {n : ℕ}

/-- Relative entropy in bits, including infinity. -/
noncomputable def blockKL (Q P : Measure Z) : ℝ≥0∞ :=
  InformationTheory.klDiv Q P / ENNReal.ofReal (Real.log 2)

/-- Mutual information expressed as expected conditional divergence for a
countable auxiliary. Zero-mass atoms contribute zero, even for singular laws. -/
noncomputable def discreteAuxMI (w : V → ℝ≥0∞) (Q : V → Measure Z) (P : Measure Z) :
    ℝ≥0∞ := ∑' v, w v * blockKL (Q v) P

/-- Time is independent and uniform. The conditional law given the pair
of auxiliary and time is the corresponding coordinate of the block law. -/
noncomputable def timeAuxMI (w : V → ℝ≥0∞) (Q : V → Measure (Fin n → Z)) (P : Measure Z) :
    ℝ≥0∞ := (n : ℝ≥0∞)⁻¹ * ∑' v, w v *
      ∑ t : Fin n, blockKL ((Q v).map (fun z => z t)) P

/-- Countable version of the external KL chain rule, superadditivity and
convexity inputs. The laws and both mutual informations are explicit. -/
structure CitedCountableKL (P : Measure Z) (w : V → ℝ≥0∞)
    (Q : V → Measure (Fin n → Z)) (B : Measure (Fin n → Z)) (S : Measure Z) : Prop where
  mixture : B = Measure.sum fun v => w v • Q v
  marginal : S = (n : ℝ≥0∞)⁻¹ • ∑ t : Fin n, B.map (fun z => z t)
  chainBlock : discreteAuxMI w Q (GeneralCode.iidMeasure P n) =
    discreteAuxMI w Q B + blockKL B (GeneralCode.iidMeasure P n)
  chainTime : timeAuxMI w Q P = timeAuxMI w Q S + blockKL S P
  superadd : ∀ v, (∑ t : Fin n, blockKL ((Q v).map (fun z => z t)) P) ≤
    blockKL (Q v) (GeneralCode.iidMeasure P n)
  superaddB : (∑ t : Fin n, blockKL (B.map (fun z => z t)) P) ≤
    blockKL B (GeneralCode.iidMeasure P n)
  convex : blockKL S P ≤ (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, blockKL (B.map (fun z => z t)) P

/-- The general-alphabet bound also permits countably many auxiliary values
and infinite mutual information. All sums are nonnegative. -/
theorem lem_sl_kl_countable (_hn : 0 < n) (P : Measure Z) [IsProbabilityMeasure P]
    (w : V → ℝ≥0∞) (_hw : ∑' v, w v = 1)
    (Q : V → Measure (Fin n → Z)) (_hQ : ∀ v, IsProbabilityMeasure (Q v))
    (B : Measure (Fin n → Z)) [IsProbabilityMeasure B] (S : Measure Z) [IsProbabilityMeasure S]
    (h : CitedCountableKL P w Q B S) :
    timeAuxMI w Q S + blockKL S P ≤ (n : ℝ≥0∞)⁻¹ * discreteAuxMI w Q B +
      (n : ℝ≥0∞)⁻¹ * blockKL B (GeneralCode.iidMeasure P n) ∧
    blockKL S P ≤ (n : ℝ≥0∞)⁻¹ * blockKL B (GeneralCode.iidMeasure P n) := by
  constructor
  · rw [← h.chainTime, ← mul_add, ← h.chainBlock]
    exact mul_le_mul_right (ENNReal.tsum_le_tsum fun v =>
      mul_le_mul_right (h.superadd v) _) _
  · exact h.convex.trans (mul_le_mul_right h.superaddB _)

/-- For any countable prior the cited identities hold at independent
product blocks, including priors with infinitely many positive atoms. -/
theorem citedCountableKL_nonvacuous (hn : 0 < n) (P : Measure Z) [IsProbabilityMeasure P]
    (w : V → ℝ≥0∞) (hw : ∑' v, w v = 1) :
    CitedCountableKL P w (fun _ => GeneralCode.iidMeasure P n)
      (GeneralCode.iidMeasure P n) P := by
  let B := GeneralCode.iidMeasure P n
  have hB : IsProbabilityMeasure B := by unfold B GeneralCode.iidMeasure; infer_instance
  have hmap : ∀ t : Fin n, B.map (fun z => z t) = P := fun t =>
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) t).map_eq
  have hb : blockKL B B = 0 := by simp [blockKL, InformationTheory.klDiv_self]
  have hp : blockKL P P = 0 := by simp [blockKL, InformationTheory.klDiv_self]
  change CitedCountableKL P w (fun _ => B) B P
  constructor
  · ext A hA
    rw [Measure.sum_apply _ hA]
    simp only [smul_apply, smul_eq_mul, ENNReal.tsum_mul_right, hw, one_mul]
  · simp_rw [hmap, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel
      (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _), one_smul]
  · change discreteAuxMI w (fun _ => B) B = discreteAuxMI w (fun _ => B) B + blockKL B B
    rw [hb, add_zero]
  · rw [hp, add_zero]
  · intro v
    change (∑ t : Fin n, blockKL (B.map (fun z => z t)) P) ≤ blockKL B B
    simp [hmap, hp, hb]
  · change (∑ t : Fin n, blockKL (B.map (fun z => z t)) P) ≤ blockKL B B
    simp [hmap, hp, hb]
  · simp [hmap, hp]

end CountableKL

/-! ### 2. Lemma 2 (`lem:gauss-mmse`): Countable `A`, Joint Law, and Variance Decomposition -/

/-- Joint law of `(W, A)` on `(Fin n → ℝ) × ℕ` with `A ~ p` (`∑' a, p a = 1`) and conditional
densities `W | (A = a) ~ f a` (`Density n`), having marginal second moment `E[W_i²] = λ`
for every coordinate `i : Fin n` (matching `W ~ N(0, λ I_n)`). -/
structure GaussJointCountable (n : ℕ) (lam : ℝ) where
  p : ℕ → ℝ
  hp_nn : ∀ a, 0 ≤ p a
  hp_sum : HasSum p 1
  f : ℕ → Density n
  hf_ent : ∀ a, HasFiniteDiffEntropy (f a)
  μ : ℕ → Fin n → ℝ
  hm1 : ∀ a i, Integrable (fun x : Fin n → ℝ => x i * (f a).pdf x) volume
  hmean : ∀ a i, ∫ x : Fin n → ℝ, x i * (f a).pdf x = μ a i
  hm2 : ∀ a i, Integrable (fun x : Fin n → ℝ => (x i) ^ 2 * (f a).pdf x) volume
  v : ℕ → ℝ
  hv_pos : ∀ a, 0 < v a
  hv_def : ∀ a, v a = (1 / (n : ℝ)) * ∑ i : Fin n, ∫ x : Fin n → ℝ, (x i - μ a i) ^ 2 * (f a).pdf x
  hvar_marg : ∀ i : Fin n, HasSum (fun a => p a * ∫ x : Fin n → ℝ, (x i) ^ 2 * (f a).pdf x) lam
  hsum_v : Summable (fun a => p a * v a)
  hsum_μ : Summable (fun a => p a * ((1 / (n : ℝ)) * ∑ i : Fin n, (μ a i) ^ 2))
  hsum_ent : Summable (fun a => p a * diffEntropy (f a))
  hsum_logv : Summable (fun a => p a * Real.log (v a))

/-- **Variance decomposition for `GaussJointCountable`:**
From the joint law `(W, A)` with `E[W_i²] = λ`, proves directly that
`∑' a, p a * ((1/n) ∑_i μ_{a,i}²) + ∑' a, p a * v_a = λ`. -/
theorem gaussJointCountable_var_decomp {n : ℕ} (hn : 0 < n) {lam : ℝ}
    (J : GaussJointCountable n lam) :
    (∑' a : ℕ, J.p a * ((1 / (n : ℝ)) * ∑ i : Fin n, (J.μ a i) ^ 2)) +
      (∑' a : ℕ, J.p a * J.v a) = lam := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  -- Pointwise identity for each `a, i`: `∫ (x_i - μ_{a,i})² f_a = ∫ x_i² f_a - μ_{a,i}²`
  have hcoord_id : ∀ a : ℕ, ∀ i : Fin n,
      (J.μ a i) ^ 2 + ∫ x : Fin n → ℝ, (x i - J.μ a i) ^ 2 * (J.f a).pdf x =
        ∫ x : Fin n → ℝ, (x i) ^ 2 * (J.f a).pdf x := fun a i => by
    have hrew : (fun x : Fin n → ℝ => (x i - J.μ a i) ^ 2 * (J.f a).pdf x) =
        fun x => (x i) ^ 2 * (J.f a).pdf x - 2 * J.μ a i * (x i * (J.f a).pdf x) +
          (J.μ a i) ^ 2 * (J.f a).pdf x := by funext x; ring
    have h1 := J.hm2 a i
    have h2 : Integrable (fun x : Fin n → ℝ => 2 * J.μ a i * (x i * (J.f a).pdf x)) volume :=
      (J.hm1 a i).const_mul _
    have h12 : Integrable (fun x : Fin n → ℝ =>
        (x i) ^ 2 * (J.f a).pdf x - 2 * J.μ a i * (x i * (J.f a).pdf x)) volume := h1.sub h2
    have h3 : Integrable (fun x : Fin n → ℝ => (J.μ a i) ^ 2 * (J.f a).pdf x) volume :=
      (J.f a).integrable.const_mul _
    rw [hrew, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
        integral_const_mul, J.hmean a i, (J.f a).integral_one]
    ring
  -- Sum over `i : Fin n` and divide by `n`
  have ha_id : ∀ a : ℕ,
      J.p a * ((1 / (n : ℝ)) * ∑ i : Fin n, (J.μ a i) ^ 2) + J.p a * J.v a =
        (1 / (n : ℝ)) * ∑ i : Fin n, J.p a * ∫ x : Fin n → ℝ, (x i) ^ 2 * (J.f a).pdf x := fun a => by
    rw [J.hv_def a, ← mul_add, ← mul_add, ← Finset.sum_add_distrib]
    simp_rw [hcoord_id a]
    rw [mul_left_comm, Finset.mul_sum]
  rw [← J.hsum_μ.tsum_add J.hsum_v]
  simp_rw [ha_id]
  have htsum_rhs : HasSum (fun a : ℕ =>
      (1 / (n : ℝ)) * ∑ i : Fin n, J.p a * ∫ x : Fin n → ℝ, (x i) ^ 2 * (J.f a).pdf x) lam := by
    have hsum_i : HasSum (fun a : ℕ => ∑ i : Fin n, J.p a * ∫ x : Fin n → ℝ, (x i) ^ 2 * (J.f a).pdf x)
        (∑ _i : Fin n, lam) :=
      hasSum_sum fun i _ => J.hvar_marg i
    have hmul := hsum_i.mul_left (1 / (n : ℝ))
    have heq : (1 / (n : ℝ)) * (∑ _i : Fin n, lam) = lam := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hn_pos]
    rwa [heq] at hmul
  exact htsum_rhs.tsum_eq

/-- **Lemma 2 (`lem:gauss-mmse`, countable `A` + joint law + variance decomposition):**
For any `J : GaussJointCountable n lam` (`n > 0`, `λ > 0`), letting
`v_avg := ∑' a, p a * v a` and
`I_bits := ((n / 2) * ln(2π e λ) - ∑' a, p a * h(f_a)) / ln 2`:
1. `v_avg ≥ λ · 2^(-2 I_bits / n)`, and
2. `∑' a, p a * ((1/n) ∑_i μ_{a,i}²) ≤ λ · (1 - 2^(-2 I_bits / n))`. -/
theorem lem_gauss_mmse_countable {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    (J : GaussJointCountable n lam) :
    let v_avg := ∑' a : ℕ, J.p a * J.v a
    let I_bits := (((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * lam) -
      ∑' a : ℕ, J.p a * diffEntropy (J.f a)) / Real.log 2
    lam * (2 : ℝ) ^ (-(2 * I_bits / (n : ℝ))) ≤ v_avg ∧
    (∑' a : ℕ, J.p a * ((1 / (n : ℝ)) * ∑ i : Fin n, (J.μ a i) ^ 2)) ≤
      lam * (1 - (2 : ℝ) ^ (-(2 * I_bits / (n : ℝ)))) := by
  intro v_avg I_bits
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- First show `0 < v_avg`: since `∑' a, p a = 1`, some `a0` has `p a0 > 0`
  have hv_avg_pos : 0 < v_avg := by
    have hex : ∃ a0 : ℕ, 0 < J.p a0 := by
      by_contra h
      push Not at h
      have h0 : ∀ a, J.p a = 0 := fun a => le_antisymm (h a) (J.hp_nn a)
      have hs := J.hp_sum.tsum_eq
      simp [h0] at hs
    obtain ⟨a0, ha0⟩ := hex
    have hle : J.p a0 * J.v a0 ≤ v_avg :=
      J.hsum_v.le_tsum a0 fun a _ => mul_nonneg (J.hp_nn a) (J.hv_pos a).le
    exact lt_of_lt_of_le (mul_pos ha0 (J.hv_pos a0)) hle
  -- Pointwise Gaussian max-entropy bound: `h(f_a) ≤ (n / 2) ln(2π e v_a)`
  have hmax : ∀ a : ℕ, diffEntropy (J.f a) ≤
      ((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * J.v a) := fun a => by
    have hm2_shift : ∀ i : Fin n,
        Integrable (fun x : Fin n → ℝ => (x i - J.μ a i) ^ 2 * (J.f a).pdf x) volume := fun i => by
      have hrew : (fun x : Fin n → ℝ => (x i - J.μ a i) ^ 2 * (J.f a).pdf x) =
          fun x => (x i) ^ 2 * (J.f a).pdf x - 2 * J.μ a i * (x i * (J.f a).pdf x) +
            (J.μ a i) ^ 2 * (J.f a).pdf x := by funext x; ring
      rw [hrew]
      exact ((J.hm2 a i).sub ((J.hm1 a i).const_mul _)).add ((J.f a).integrable.const_mul _)
    exact diffEntropy_le_gaussian_nd hn (J.f a) (J.hf_ent a) (J.hv_pos a) hm2_shift (J.hv_def a).symm.le
  -- Countable Jensen for `log` via the tangent inequality `log(v_a / v_avg) ≤ v_a / v_avg - 1`
  have hjensen : ∑' a : ℕ, J.p a * Real.log (J.v a) ≤ Real.log v_avg := by
    have hpt : ∀ a : ℕ, J.p a * Real.log (J.v a) ≤
        J.p a * Real.log v_avg + (1 / v_avg) * (J.p a * J.v a) - J.p a := fun a => by
      have htan : Real.log (J.v a / v_avg) ≤ J.v a / v_avg - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (J.hv_pos a) hv_avg_pos)
      rw [Real.log_div (ne_of_gt (J.hv_pos a)) (ne_of_gt hv_avg_pos)] at htan
      have hmul := mul_le_mul_of_nonneg_left htan (J.hp_nn a)
      have : J.p a * (J.v a / v_avg - 1) = (1 / v_avg) * (J.p a * J.v a) - J.p a := by ring
      linarith
    have hrhs_sum : HasSum (fun a : ℕ =>
        J.p a * Real.log v_avg + (1 / v_avg) * (J.p a * J.v a) - J.p a) (Real.log v_avg) := by
      have h1 : HasSum (fun a : ℕ => J.p a * Real.log v_avg) (1 * Real.log v_avg) :=
        J.hp_sum.mul_right (Real.log v_avg)
      have h2 : HasSum (fun a : ℕ => (1 / v_avg) * (J.p a * J.v a)) ((1 / v_avg) * v_avg) :=
        J.hsum_v.hasSum.mul_left (1 / v_avg)
      have h3 := (h1.add h2).sub J.hp_sum
      have heq : 1 * Real.log v_avg + (1 / v_avg) * v_avg - 1 = Real.log v_avg := by
        field_simp [ne_of_gt hv_avg_pos]; ring
      rwa [heq] at h3
    calc ∑' a : ℕ, J.p a * Real.log (J.v a)
        ≤ ∑' a : ℕ, (J.p a * Real.log v_avg + (1 / v_avg) * (J.p a * J.v a) - J.p a) :=
          J.hsum_logv.tsum_le_tsum hpt hrhs_sum.summable
      _ = Real.log v_avg := hrhs_sum.tsum_eq
  -- Combine `hmax` and `hjensen` to get `∑' a, p a * h(f_a) ≤ (n/2) ln(2π e v_avg)`
  have hent_le : ∑' a : ℕ, J.p a * diffEntropy (J.f a) ≤
      ((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * v_avg) := by
    have hsplit : ∀ a : ℕ, J.p a * (((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * J.v a)) =
        J.p a * (((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1)) +
        ((n : ℝ) / 2) * (J.p a * Real.log (J.v a)) := fun a => by
      have hpos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
      rw [Real.log_mul (ne_of_gt hpos) (ne_of_gt (J.hv_pos a))]; ring
    have hsum_rhs : Summable (fun a : ℕ =>
        J.p a * (((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * J.v a))) := by
      simp_rw [hsplit]
      exact (J.hp_sum.summable.mul_right _).add (J.hsum_logv.mul_left _)
    calc ∑' a : ℕ, J.p a * diffEntropy (J.f a)
        ≤ ∑' a : ℕ, J.p a * (((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * J.v a)) :=
          J.hsum_ent.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hmax a) (J.hp_nn a)) hsum_rhs
      _ = (∑' a : ℕ, J.p a * (((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1))) +
          ((n : ℝ) / 2) * (∑' a : ℕ, J.p a * Real.log (J.v a)) := by
          simp_rw [hsplit]
          rw [(J.hp_sum.summable.mul_right _).tsum_add (J.hsum_logv.mul_left _), tsum_mul_left]
      _ = ((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1) +
          ((n : ℝ) / 2) * (∑' a : ℕ, J.p a * Real.log (J.v a)) := by
          rw [tsum_mul_right, J.hp_sum.tsum_eq, one_mul]
      _ ≤ ((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1) + ((n : ℝ) / 2) * Real.log v_avg := by
          gcongr
      _ = ((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * v_avg) := by
          have hpos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
          rw [Real.log_mul (ne_of_gt hpos) (ne_of_gt hv_avg_pos)]; ring
  -- Deduce `v_avg ≥ λ * 2^(-2 I_bits / n)`
  have h1 : lam * (2 : ℝ) ^ (-(2 * I_bits / (n : ℝ))) ≤ v_avg := by
    have hlog_ge : ((n : ℝ) / 2) * Real.log (lam / v_avg) ≤ I_bits * Real.log 2 := by
      have h2pi_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
      have hIeq : I_bits * Real.log 2 =
          ((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * lam) -
            ∑' a : ℕ, J.p a * diffEntropy (J.f a) := by
        dsimp only [I_bits]; field_simp [ne_of_gt hlog2_pos]
      rw [hIeq, Real.log_div (ne_of_gt hlam) (ne_of_gt hv_avg_pos),
          Real.log_mul (ne_of_gt h2pi_pos) (ne_of_gt hlam)]
      have hent' := hent_le
      rw [Real.log_mul (ne_of_gt h2pi_pos) (ne_of_gt hv_avg_pos)] at hent'
      linarith
    have hlog_div : Real.log (lam / v_avg) ≤ (2 * I_bits / (n : ℝ)) * Real.log 2 := by
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ))
      have hl : (2 / (n : ℝ)) * (((n : ℝ) / 2) * Real.log (lam / v_avg)) = Real.log (lam / v_avg) := by
        field_simp [hn_ne]
      have hr : (2 / (n : ℝ)) * (I_bits * Real.log 2) = (2 * I_bits / (n : ℝ)) * Real.log 2 := by
        field_simp [hn_ne]
      linarith
    have hexp : lam / v_avg ≤ (2 : ℝ) ^ (2 * I_bits / (n : ℝ)) := by
      calc lam / v_avg = Real.exp (Real.log (lam / v_avg)) :=
            (Real.exp_log (div_pos hlam hv_avg_pos)).symm
        _ ≤ Real.exp ((2 * I_bits / (n : ℝ)) * Real.log 2) := Real.exp_le_exp.mpr hlog_div
        _ = (2 : ℝ) ^ (2 * I_bits / (n : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hmul := mul_le_mul_of_nonneg_right hexp hv_avg_pos.le
    rw [div_mul_cancel₀ _ (ne_of_gt hv_avg_pos)] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(2 * I_bits / (n : ℝ)))).le
    have hcancel : (2 : ℝ) ^ (2 * I_bits / (n : ℝ)) * v_avg * (2 : ℝ) ^ (-(2 * I_bits / (n : ℝ))) = v_avg := by
      rw [mul_right_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
    linarith
  -- Combine with the proved variance decomposition for part 2!
  have hvd := gaussJointCountable_var_decomp hn J
  exact ⟨h1, by linarith⟩

/-! ### 3. Lemma 3 (`lem:tv-sc`): General-Alphabet TV Soft-Covering Bound (Cuff 2013, Thm. VII.1) -/

/-- **Lemma 3 (`lem:tv-sc`, general alphabets — Cuff 2013, Thm. VII.1):**
Specialized directly from `CitedCuffSoftCovering`: for any probability measure `PU`, transition
kernel `W`, output marginal `ν`, blocklength `n`, codebook size `N > 0`, and threshold `α ∈ ℝ`,
the expected block TV distance satisfies `E[TV(F, ν^{⊗n})] ≤ P(i(U^n; T^n) > n α) + (1/2) √(2^{n α} / N)`.
(For finite alphabets, `tv_soft_covering_finite` in `DiscreteCore.lean` proves this unconditionally.) -/
theorem lem_tv_sc_general {U T : Type*} [MeasurableSpace U] [MeasurableSpace T]
    (PU : Measure U) [IsProbabilityMeasure PU]
    (W : U → Measure T) (hW : ∀ u, IsProbabilityMeasure (W u))
    (ν : Measure T) [IsProbabilityMeasure ν]
    (hMeas : ∀ A, MeasurableSet A → Measurable (fun u => W u A))
    (hMarg : ∀ A, MeasurableSet A → ν A = ∫⁻ u, W u A ∂PU)
    (hAC : ∀ᵐ u ∂PU, W u ≪ ν)
    (hCuff : CitedCuffSoftCovering PU W ν)
    (n N : ℕ) (hN : 0 < N) (α : ℝ) :
    bookExpectedTV PU W ν n N ≤ bookTail PU W ν n α +
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * α) / (N : ℝ)) :=
  hCuff.bound hW hMeas hMarg hAC n N hN α

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
