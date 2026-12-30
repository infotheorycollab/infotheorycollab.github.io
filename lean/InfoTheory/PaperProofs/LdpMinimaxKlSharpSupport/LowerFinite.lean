import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.WeakLimit
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.BayesFunctional
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.ChannelRisk
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiTwoSided

/-!
# Finite-sample lower bound by likelihood-ratio functionals

`PatChan ℓ a Q` means `Q(y|x) = a_y ℓ_y(x)` for a fixed positive pattern `ℓ`. It covers staircase
channels (`ℓ_S = w_S`, `a = μ`) and any fixed channel whose used outputs are positive.
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ} {α : Type*} [Fintype α]

/-- The pairing `ℓ_y · b`. -/
def lp (ℓ : α → Fin k → ℝ) (b : Fin k → ℝ) (y : α) : ℝ := ∑ i, b i * ℓ y i

/-- `Q(y|x) = a_y ℓ_y(x)` with nonnegative weights. -/
structure PatChan (ℓ : α → Fin k → ℝ) (a : α → ℝ) (Q : DMC (Fin k) α) : Prop where
  nonneg : ∀ y, 0 ≤ a y
  eq : ∀ x y, Q.trans x y = a y * ℓ y x

variable {ℓ : α → Fin k → ℝ} {a : α → ℝ} {Q : DMC (Fin k) α}

lemma PatChan.marg (h : PatChan ℓ a Q) (b : Fin k → ℝ) (y : α) :
    outputMarginal Q b y = a y * lp ℓ b y := by
  unfold outputMarginal lp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h.eq]; ring

lemma lp_pos (hℓ : ∀ y x, 0 < ℓ y x) (p : ProbDist (Fin k)) (y : α) : 0 < lp ℓ p.pmf y := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < p.pmf i := by
    by_contra hno; push Not at hno
    have h1 : ∑ i, p.pmf i ≤ 0 := Finset.sum_nonpos fun i _ => hno i
    have h2 : ∑ i, p.pmf i = 1 := p.sum_one
    linarith
  exact Finset.sum_pos' (fun i _ => mul_nonneg (p.nonneg i) (hℓ y i).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (hℓ y i)⟩

lemma lp_add_smul (p b : Fin k → ℝ) (s : ℝ) (y : α) :
    lp ℓ (fun i => p i + b i * s) y = lp ℓ p y + s * lp ℓ b y := by
  unfold lp
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Relative score of the direction `b` at `p`. -/
noncomputable def score (ℓ : α → Fin k → ℝ) (p b : Fin k → ℝ) (y : α) : ℝ := lp ℓ b y / lp ℓ p y

/-- Finite-sample reduction: for a finite set of local alternatives `p₀ + b_l / √n`, the scaled
minimax risk dominates the baseline expectation of the posterior-loss functional evaluated at the
exact log-likelihood ratios. -/
theorem finite_lower (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) {n : ℕ} (hn : 0 < n)
    (p₀ : ProbDist (Fin k)) {M : ℕ} (b : Fin M → Fin k → ℝ) (hb0 : ∀ l, ∑ i, b l i = 0)
    (hb : ∀ l, ∀ i ∈ zeroSet p₀.pmf, 0 ≤ b l i) (w : Fin M → ℝ≥0) (hw : ∑ l, w l = 1)
    (hpl : ∀ l i, 0 ≤ p₀.pmf i + b l i * (Real.sqrt n)⁻¹)
    (hu : ∀ l y, 0 < 1 + (Real.sqrt n)⁻¹ * score ℓ p₀.pmf (b l) y) :
    ∑ y : Fin n → α, ENNReal.ofReal (∏ r, outputMarginal Q p₀.pmf (y r)) *
      ENNReal.ofReal (gF (fun l => (w l : ℝ)) (fun l (i : zeroSet p₀.pmf) => b l i)
        (fun l => ∑ r, Real.log (1 + (Real.sqrt n)⁻¹ * score ℓ p₀.pmf (b l) (y r)))) ≤
      ENNReal.ofReal (Real.sqrt n) * minimaxRisk Q n := by
  set s := (Real.sqrt n)⁻¹
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hss : Real.sqrt n * s = 1 := mul_inv_cancel₀ hsq.ne'
  have hwR : ∑ l, (w l : ℝ) = 1 := by rw [← NNReal.coe_sum, hw]; rfl
  have hw0 : ∀ l, 0 ≤ (w l : ℝ) := fun l => (w l).coe_nonneg
  let h : Fin M → zeroSet p₀.pmf → ℝ := fun l i => b l i
  have hh : ∀ l i, 0 ≤ h l i := fun l i => hb l i i.2
  let pl : Fin M → ProbDist (Fin k) := fun l =>
    ⟨fun i => p₀.pmf i + b l i * s, hpl l, by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hb0 l, p₀.sum_one]; ring⟩
  let L : (Fin n → α) → Fin M → ℝ := fun y l => ∑ r, Real.log (1 + s * score ℓ p₀.pmf (b l) (y r))
  let P : (Fin n → α) → ℝ := fun y => ∏ r, outputMarginal Q p₀.pmf (y r)
  have hP : ∀ y, 0 ≤ P y := fun y => Finset.prod_nonneg fun r _ => outputMarginal_nonneg Q p₀.nonneg _
  have hLR : ∀ y l, P y * Real.exp (L y l) = ∏ r, outputMarginal Q (pl l).pmf (y r) := by
    intro y l
    simp only [P, L]
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Real.exp_log (hu l (y r)), hQ.marg, hQ.marg]
    have h1 := (lp_pos hℓ p₀ (y r)).ne'
    have h2 : lp ℓ (pl l).pmf (y r) = lp ℓ p₀.pmf (y r) + s * lp ℓ (b l) (y r) :=
      lp_add_smul _ _ _ _
    rw [h2, score]; field_simp
  rw [minimaxRisk, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hsq).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun est => ?_
  set X := ⨆ p : ProbDist (Fin k), ENNReal.ofReal (expRisk Q n est p)
  have hloss : ∀ y l, loss (h l) (fun i => Real.sqrt n * (est y).1.pmf i) ≤
      Real.sqrt n * klNat (pl l).pmf (est y).1.pmf := by
    intro y l
    rw [klNat_eq_sum_phi (pl l).nonneg (pl l).sum_one (est y).2 (est y).1.sum_one, Finset.mul_sum]
    have e : ∀ i, Real.sqrt n * phi ((pl l).pmf i) ((est y).1.pmf i) =
        phi (Real.sqrt n * (pl l).pmf i) (Real.sqrt n * (est y).1.pmf i) := fun i =>
      (phi_homog hsq).symm
    simp only [e]
    have e2 : loss (h l) (fun i => Real.sqrt n * (est y).1.pmf i) =
        ∑ i ∈ zeroSet p₀.pmf, phi (Real.sqrt n * (pl l).pmf i) (Real.sqrt n * (est y).1.pmf i) := by
      rw [← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : p₀.pmf i = 0 := mem_zeroSet.mp i.2
      have h1 : Real.sqrt n * (pl l).pmf i = h l i := by
        simp only [pl, h, h0, zero_add]
        rw [mul_comm (b l i), ← mul_assoc, hss, one_mul]
      rw [h1]
    rw [e2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      phi_nonneg (mul_nonneg hsq.le ((pl l).nonneg i)) (mul_pos hsq ((est y).2 i))
  have hreal : ∑ y, P y * gF (fun l => (w l : ℝ)) h (L y) ≤
      ∑ l, (w l : ℝ) * (Real.sqrt n * expRisk Q n est (pl l)) := by
    calc _ ≤ ∑ y, P y * ∑ l, (w l : ℝ) * Real.exp (L y l) *
          loss (h l) (fun i => Real.sqrt n * (est y).1.pmf i) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (gF_le hw0 hwR hh _ fun i => mul_pos hsq ((est y).2 i)) (hP y)
      _ = ∑ l, (w l : ℝ) * ∑ y, (P y * Real.exp (L y l)) *
          loss (h l) (fun i => Real.sqrt n * (est y).1.pmf i) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y _ => by ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hw0 l)
          rw [expRisk, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          rw [hLR y l]
          have hp : 0 ≤ ∏ r, outputMarginal Q (pl l).pmf (y r) :=
            Finset.prod_nonneg fun r _ => outputMarginal_nonneg Q (pl l).nonneg _
          calc _ ≤ _ := mul_le_mul_of_nonneg_left (hloss y l) hp
            _ = _ := by ring
  calc _ = ENNReal.ofReal (∑ y, P y * gF (fun l => (w l : ℝ)) h (L y)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hP y) (gF_nonneg hw0 hwR hh _)]
        exact Finset.sum_congr rfl fun y _ => (ENNReal.ofReal_mul (hP y)).symm
    _ ≤ ENNReal.ofReal (∑ l, (w l : ℝ) * (Real.sqrt n * expRisk Q n est (pl l))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ∑ l, (w l : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt n) * ENNReal.ofReal (expRisk Q n est (pl l))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (hw0 l)
          (mul_nonneg hsq.le (expRisk_nonneg Q n est _))]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ENNReal.ofReal_mul (hw0 l), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul hsq.le]
    _ ≤ ∑ l, (w l : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt n) * X) := by
        refine Finset.sum_le_sum fun l _ => ?_
        gcongr
        exact le_iSup (fun p : ProbDist (Fin k) => ENNReal.ofReal (expRisk Q n est p)) (pl l)
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.coe_finsetSum, hw, ENNReal.coe_one, one_mul]

/-! ### The Gaussian side -/

variable {κ ι J : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [Fintype J]

lemma sum_lintegral_gLR {S : Matrix κ κ ℝ} (hS : S.PosDef) (θ : J → κ → ℝ)
    (w : J → ℝ≥0) {F : J → EuclideanSpace ℝ κ → ℝ} (hF : ∀ j, Measurable (F j))
    (hF0 : ∀ j x, 0 ≤ F j x) :
    ∑ j, (w j : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (F j x) ∂(gN (θ j) S) =
      ∫⁻ x, ENNReal.ofReal (∑ j, (w j * gLR S (θ j) x) * F j x) ∂(gN 0 S) := by
  have hm : ∀ j, Measurable fun x => ENNReal.ofReal (gLR S (θ j) x) * ENNReal.ofReal (F j x) :=
    fun j => (continuous_gLR S (θ j)).measurable.ennreal_ofReal.mul (hF j).ennreal_ofReal
  calc _ = ∑ j, ∫⁻ x, (w j : ℝ≥0∞) * (ENNReal.ofReal (gLR S (θ j) x) * ENNReal.ofReal (F j x))
        ∂(gN 0 S) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_gLR hS (θ j) (hF j).ennreal_ofReal, lintegral_const_mul _ (hm j)]
    _ = ∫⁻ x, ∑ j, (w j : ℝ≥0∞) * (ENNReal.ofReal (gLR S (θ j) x) * ENNReal.ofReal (F j x))
        ∂(gN 0 S) := (lintegral_finsetSum _ fun j _ => (hm j).const_mul _).symm
    _ = _ := by
        refine lintegral_congr fun x => ?_
        have hg : ∀ j, 0 ≤ gLR S (θ j) x := fun j => (Real.exp_pos _).le
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (w j).coe_nonneg (hg j)) (hF0 j x)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (w j).coe_nonneg (hg j)),
          ENNReal.ofReal_mul (w j).coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_assoc]

/-- The Bayes risk of a finite Gaussian shift family is at most the integrated posterior-loss
functional of its log-likelihood ratios. -/
theorem bayes_le_gF (θ : J → κ → ℝ) {h : J → ι → ℝ} (hh : ∀ j i, 0 ≤ h j i) (w : J → ℝ≥0)
    (hw : ∑ j, w j = 1) :
    bayes (fun j => gN (θ j) 1) h w ≤
      ∫⁻ z, ENNReal.ofReal (gF (fun j => (w j : ℝ)) h
        (fun j => θ j ⬝ᵥ z.ofLp - θ j ⬝ᵥ θ j / 2)) ∂(gN 0 (1 : Matrix κ κ ℝ)) := by
  have hwR : ∑ l, (w l : ℝ) = 1 := by rw [← NNReal.coe_sum, hw]; rfl
  have hw0 : ∀ l, 0 ≤ (w l : ℝ) := fun l => (w l).coe_nonneg
  let W : J → ℝ := fun j => (w j : ℝ)
  let L : EuclideanSpace ℝ κ → J → ℝ := fun z j => θ j ⬝ᵥ z.ofLp - θ j ⬝ᵥ θ j / 2
  have hLc : Continuous L := by
    refine continuous_pi fun j => ?_
    simp only [L, dotProduct]
    exact (continuous_finsetSum _ fun i _ => by fun_prop).sub continuous_const
  have hg : ∀ j z, gLR (1 : Matrix κ κ ℝ) (θ j) z = Real.exp (L z j) := by
    intro j z; simp [gLR, L]
  have hDc : Continuous fun z => gD W (L z) := by
    have : Continuous (gD W) := by unfold gD; fun_prop
    exact this.comp hLc
  have hSc : ∀ i, Continuous fun z => gS W h (L z) i := fun i => by
    have : Continuous fun l => gS W h l i := by unfold gS; fun_prop
    exact this.comp hLc
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεR : (0:ℝ) < ε := hε
  let η : ℝ := ε / (Fintype.card ι + 1)
  have hη : 0 < η := by positivity
  have hηc : Fintype.card ι * η ≤ ε := by
    simp only [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  let u : Rule (EuclideanSpace ℝ κ) ι := ⟨fun z i => gS W h (L z) i / gD W (L z) + η,
    measurable_pi_iff.mpr fun i => ((hSc i).measurable.div hDc.measurable).add_const _,
    fun z i => add_pos_of_nonneg_of_pos
      (div_nonneg (gS_nonneg hw0 hh _ i) (gD_pos hw0 hwR _).le) hη⟩
  have hc : 0 ≤ Fintype.card ι * η := by positivity
  have hFc : Continuous fun z => gF W h (L z) := (continuous_gF hw0 hwR).comp hLc
  calc bayes (fun j => gN (θ j) 1) h w
      ≤ ∑ j, (w j : ℝ≥0∞) * mRisk (gN (θ j) 1) (h j) u.1 := bayes_le u
    _ = ∫⁻ z, ENNReal.ofReal (∑ j, (w j * gLR 1 (θ j) z) * loss (h j) (u.1 z)) ∂(gN 0 1) :=
        sum_lintegral_gLR PosDef.one θ w (fun j => (measurable_loss (h j)).comp u.meas)
          fun j z => loss_nonneg (hh j) (u.pos z)
    _ ≤ ∫⁻ z, (ENNReal.ofReal (gF W h (L z)) +
          ENNReal.ofReal (∑ j, (w j * gLR 1 (θ j) z) * (Fintype.card ι * η))) ∂(gN 0 1) := by
        refine lintegral_mono fun z => ?_
        have e : ∑ j, ((w j : ℝ) * gLR 1 (θ j) z) * (Fintype.card ι * η) =
            gD W (L z) * (Fintype.card ι * η) := by
          rw [gD, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [hg]
        rw [e, ← ENNReal.ofReal_add (gF_nonneg hw0 hwR hh _) (mul_nonneg (gD_pos hw0 hwR _).le hc)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := gF_ge hw0 hwR hh (L z) hη
        simpa only [hg] using this
    _ = ∫⁻ z, ENNReal.ofReal (gF W h (L z)) ∂(gN 0 1) +
          ∑ j, (w j : ℝ≥0∞) * ∫⁻ _z, ENNReal.ofReal (Fintype.card ι * η) ∂(gN (θ j) 1) := by
        rw [lintegral_add_left hFc.measurable.ennreal_ofReal,
          sum_lintegral_gLR PosDef.one θ w (fun _ => measurable_const) fun _ _ => hc]
    _ ≤ _ := by
        gcongr
        simp only [lintegral_const, measure_univ, mul_one]
        rw [← Finset.sum_mul, ← ENNReal.coe_finsetSum, hw, ENNReal.coe_one, one_mul,
          ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hηc

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
