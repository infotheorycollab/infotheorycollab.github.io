import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Experiment
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Finite-prior minimax theorem for generalized KL loss

For an experiment whose laws are all absolutely continuous with respect to one of them, the
minimax risk over strictly positive rules is the supremum of the Bayes risks of finite priors.
The proof separates the convex set of finite risk vectors, and removes the restriction to
finitely many parameters by a minimal-norm argument for square roots of rules in `L²`.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

section Hilbert

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Closed convex sets with the bounded finite intersection property have a common point. -/
theorem exists_mem_all_of_finite_bounded [DecidableEq Θ] (C : Θ → Set E)
    (hcl : ∀ θ, IsClosed (C θ)) (hcv : ∀ θ, Convex ℝ (C θ)) (R : ℝ)
    (hfin : ∀ F : Finset Θ, ∃ x : E, (∀ θ ∈ F, x ∈ C θ) ∧ ‖x‖ ^ 2 ≤ R) :
    ∃ x, ∀ θ, x ∈ C θ := by
  let K : Finset Θ → Set E := fun F => ⋂ θ ∈ F, C θ
  have hKcv : ∀ F, Convex ℝ (K F) := fun F => convex_iInter₂ fun θ _ => hcv θ
  have hKcl : ∀ F, IsClosed (K F) := fun F => isClosed_biInter fun θ _ => hcl θ
  have hKmem : ∀ F x, x ∈ K F ↔ ∀ θ ∈ F, x ∈ C θ := fun F x => by simp [K]
  have hKne : ∀ F, (K F).Nonempty := fun F => by
    obtain ⟨x, hx, _⟩ := hfin F; exact ⟨x, (hKmem F x).mpr hx⟩
  have hex : ∀ F, ∃ v ∈ K F, ∀ y ∈ K F, ‖y - v‖ ^ 2 ≤ ‖y‖ ^ 2 - ‖v‖ ^ 2 := by
    intro F
    obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex (hKne F)
      (hKcl F).isComplete (hKcv F) (0 : E)
    refine ⟨v, hv, fun y hy => ?_⟩
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero (hKcv F) hv).mp hmin y hy
    have h2 : ‖y‖ ^ 2 = ‖y - v‖ ^ 2 + 2 * inner ℝ (y - v) v + ‖v‖ ^ 2 := by
      have := norm_add_sq_real (y - v) v
      simpa using this
    have h3 : inner ℝ (0 - v) (y - v) = - inner ℝ (y - v) v := by
      rw [zero_sub, inner_neg_left, real_inner_comm]
    rw [h3] at h1
    linarith
  choose x hxK hx using hex
  have hmono : ∀ F G, F ⊆ G → x G ∈ K F := fun F G h =>
    (hKmem F _).mpr fun θ hθ => (hKmem G _).mp (hxK G) θ (h hθ)
  have hbd : ∀ F, ‖x F‖ ^ 2 ≤ R := by
    intro F
    obtain ⟨y, hy, hyR⟩ := hfin F
    have := hx F y ((hKmem F y).mpr hy)
    nlinarith [sq_nonneg ‖y - x F‖]
  let s := ⨆ F, ‖x F‖ ^ 2
  have hbdd : BddAbove (range fun F => ‖x F‖ ^ 2) := ⟨R, by rintro _ ⟨F, rfl⟩; exact hbd F⟩
  have hcau : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨F, hF⟩ := exists_lt_of_lt_ciSup (show s - ε ^ 2 < s by nlinarith [pow_pos hε 2])
    refine ⟨F, fun G hG => ?_⟩
    have h1 := hx F (x G) (hmono F G hG)
    have h2 : ‖x G‖ ^ 2 ≤ s := le_ciSup hbdd G
    rw [dist_eq_norm]
    have : ‖x G - x F‖ ^ 2 < ε ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le this
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨z, fun θ => (hcl θ).mem_of_tendsto hz ?_⟩
  filter_upwards [eventually_ge_atTop {θ}] with F hF
  exact (hKmem F _).mp (hxK F) θ (hF (Finset.mem_singleton_self θ))

end Hilbert

variable {Ω Θ ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Pointwise convex combination of two rules. -/
noncomputable def Rule.mix (v₁ v₂ : Rule Ω ι) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : Rule Ω ι :=
  ⟨fun x i => a * v₁.1 x i + b * v₂.1 x i,
    measurable_pi_iff.mpr fun i => ((v₁.meas_i i).const_mul a).add ((v₂.meas_i i).const_mul b),
    fun x i => by
      have h1 := v₁.pos x i; have h2 := v₂.pos x i
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; simpa using h2
      · have := mul_pos ha' h1; have := mul_nonneg hb h2.le; linarith⟩

lemma loss_mix_le {h : ι → ℝ} (hh : ∀ i, 0 ≤ h i) (v₁ v₂ : Rule Ω ι) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x : Ω) :
    loss h ((v₁.mix v₂ a b ha hb hab).1 x) ≤ a * loss h (v₁.1 x) + b * loss h (v₂.1 x) := by
  unfold loss
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simpa [smul_eq_mul, Rule.mix] using
      (phi_convex_v (hh i)).2 (v₁.pos x i) (v₂.pos x i) ha hb hab

/-- Finite minimax theorem: if every prior on a finite parameter set has Bayes risk at most `c`,
some rule has risk at most `c + ε` at all parameters. -/
theorem exists_rule_of_bayes_le {J : Type*} [Fintype J] [Nonempty J] {P : J → Measure Ω}
    [∀ j, IsProbabilityMeasure (P j)] {h : J → ι → ℝ} (hh : ∀ j i, 0 ≤ h j i) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ w : J → ℝ≥0, ∑ j, w j = 1 → bayes P h w ≤ ENNReal.ofReal c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Rule Ω ι, ∀ j, mRisk (P j) (h j) v.1 ≤ ENNReal.ofReal (c + ε) := by
  classical
  by_contra hno
  push Not at hno
  let S : Set (J → ℝ) := {r | ∀ j, r j < c + ε}
  let U : Set (J → ℝ) := {r | (∀ j, 0 ≤ r j) ∧ ∃ v : Rule Ω ι, ∀ j,
    mRisk (P j) (h j) v.1 ≤ ENNReal.ofReal (r j)}
  have hSo : IsOpen S := by
    have : S = ⋂ j, {r : J → ℝ | r j < c + ε} := by ext; simp [S]
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j) continuous_const
  have hScv : Convex ℝ S := by
    intro r hr r' hr' a b ha hb hab j
    have h1 := hr j; have h2 := hr' j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simpa using h2
    · nlinarith [mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2.le hb]
  have hUcv : Convex ℝ U := by
    rintro r ⟨hr0, v, hv⟩ r' ⟨hr0', v', hv'⟩ a b ha hb hab
    refine ⟨fun j => by
      have := mul_nonneg ha (hr0 j); have := mul_nonneg hb (hr0' j)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith,
      v.mix v' a b ha hb hab, fun j => ?_⟩
    calc mRisk (P j) (h j) (v.mix v' a b ha hb hab).1
        ≤ ∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (loss (h j) (v.1 x)) +
            ENNReal.ofReal b * ENNReal.ofReal (loss (h j) (v'.1 x))) ∂(P j) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add
            (mul_nonneg ha (loss_nonneg (hh j) (v.pos x)))
            (mul_nonneg hb (loss_nonneg (hh j) (v'.pos x)))]
          exact ENNReal.ofReal_le_ofReal (loss_mix_le (hh j) v v' ha hb hab x)
      _ = ENNReal.ofReal a * mRisk (P j) (h j) v.1 +
            ENNReal.ofReal b * mRisk (P j) (h j) v'.1 := by
          rw [lintegral_add_left ((v.meas_loss (h j)).const_mul _),
            lintegral_const_mul _ (v.meas_loss (h j)), lintegral_const_mul _ (v'.meas_loss (h j))]
          rfl
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal (r j) +
            ENNReal.ofReal b * ENNReal.ofReal (r' j) := by
          gcongr
          · exact hv j
          · exact hv' j
      _ = _ := by
          rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add
            (mul_nonneg ha (hr0 j)) (mul_nonneg hb (hr0' j))]
          simp
  have hdisj : Disjoint S U := by
    rw [Set.disjoint_left]
    rintro r hr ⟨_, v, hv⟩
    obtain ⟨j, hj⟩ := hno v
    exact absurd ((hv j).trans (ENNReal.ofReal_le_ofReal (hr j).le)) (not_le.mpr hj)
  obtain ⟨f, u, hfS, hfU⟩ := geometric_hahn_banach_open hScv hSo hUcv hdisj
  let a : J → ℝ := fun j => f (Pi.single j 1)
  have hf : ∀ r : J → ℝ, f r = ∑ j, a j * r j := by
    intro r
    have : r = ∑ j, r j • (Pi.single j (1 : ℝ) : J → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [a, mul_comm]
  have hconst : ∀ t < c + ε, (∑ j, a j) * t < u := by
    intro t ht
    have := hfS (fun _ => t) (fun _ => ht)
    rwa [hf, ← Finset.sum_mul] at this
  have ha0 : ∀ j, 0 ≤ a j := by
    intro j
    by_contra hneg
    push Not at hneg
    set A := (∑ j, a j) * c
    have h1 : ∀ t : ℝ, 0 ≤ t → A - t * a j < u := by
      intro t ht
      have := hfS (fun i => c - t * (Pi.single j (1 : ℝ) : J → ℝ) i) (fun i => by
        have : 0 ≤ t * (Pi.single j (1 : ℝ) : J → ℝ) i :=
          mul_nonneg ht (by by_cases hi : i = j <;> simp [Pi.single_apply, hi])
        dsimp only; linarith)
      rw [hf] at this
      have h2 : ∑ i, a i * (c - t * (Pi.single j (1 : ℝ) : J → ℝ) i) = A - t * a j := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, A]
        congr 1
        simp [Pi.single_apply]; ring
      rwa [h2] at this
    have h3 := h1 (max 0 ((u - A) / (-a j))) (le_max_left _ _)
    have h4 : (u - A) / (-a j) * (-a j) = u - A := div_mul_cancel₀ _ (by linarith)
    nlinarith [le_max_right 0 ((u - A) / (-a j))]
  -- finite-risk clipped rules lie in `U`
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ j i, h j i ≤ B := by
    refine ⟨1 + ∑ j, ∑ i, h j i, by
      have : 0 ≤ ∑ j, ∑ i, h j i := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hh j i
      linarith, fun j i => ?_⟩
    have h1 : h j i ≤ ∑ i, h j i := Finset.single_le_sum (fun i _ => hh j i) (Finset.mem_univ i)
    have h2 : ∑ i, h j i ≤ ∑ j, ∑ i, h j i := Finset.single_le_sum
      (f := fun j => ∑ i, h j i) (fun j _ => Finset.sum_nonneg fun i _ => hh j i) (Finset.mem_univ j)
    linarith
  let η : ℝ := min 1 (ε / 8 / (Fintype.card ι + 1))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hηB : η ≤ B := (min_le_left _ _).trans hB1
  have hηc : Fintype.card ι * η ≤ ε / 8 := by
    have h1 : η ≤ ε / 8 / (Fintype.card ι + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hclip : ∀ v : Rule Ω ι, u ≤ ∑ j, a j *
      (mRisk (P j) (h j) (v.clip η B hη (hη.trans_le hηB)).1).toReal := by
    intro v
    rw [← hf]
    refine hfU _ ⟨fun j => ENNReal.toReal_nonneg, v.clip η B hη (hη.trans_le hηB), fun j => ?_⟩
    rw [ENNReal.ofReal_toReal]
    exact ((mRisk_lt_top_of_bdd fun x => loss_clip_le (hh j) (hB j) hη hηB v x).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hApos : 0 < ∑ j, a j := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => ha0 j) fun h0 => ?_
    have h1 : ∀ j, a j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha0 j).mp h0.symm j (Finset.mem_univ j)
    have h2 := hconst c (by linarith)
    have h3 := hclip Rule.one
    simp only [h1, zero_mul, Finset.sum_const_zero] at h2 h3
    linarith
  set A := ∑ j, a j
  let w : J → ℝ≥0 := fun j => Real.toNNReal (a j / A)
  have hwr : ∀ j, (w j : ℝ) = a j / A := fun j =>
    Real.coe_toNNReal _ (div_nonneg (ha0 j) hApos.le)
  have hw : ∑ j, w j = 1 := by
    apply NNReal.coe_injective
    push_cast
    simp only [hwr]
    rw [← Finset.sum_div, div_self hApos.ne']
  have hlt : bayes P h w < ENNReal.ofReal (c + ε / 8) :=
    (hc w hw).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨v, hv⟩ := iInf_lt_iff.mp hlt
  have hsum : ∑ j, (w j : ℝ≥0∞) * mRisk (P j) (h j) (v.clip η B hη (hη.trans_le hηB)).1 ≤
      ENNReal.ofReal (c + ε / 4) := by
    calc _ ≤ ∑ j, (w j : ℝ≥0∞) * (mRisk (P j) (h j) v.1 + ENNReal.ofReal (ε / 8)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          gcongr
          exact (mRisk_clip_le (hh j) (hB j) hη hηB v).trans
            (by gcongr)
      _ = (∑ j, (w j : ℝ≥0∞) * mRisk (P j) (h j) v.1) + ENNReal.ofReal (ε / 8) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          rw [← ENNReal.coe_finsetSum, hw]; simp
      _ ≤ ENNReal.ofReal (c + ε / 8) + ENNReal.ofReal (ε / 8) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  have hfinite : ∀ j, mRisk (P j) (h j) (v.clip η B hη (hη.trans_le hηB)).1 ≠ ∞ := fun j =>
    ((mRisk_lt_top_of_bdd fun x => loss_clip_le (hh j) (hB j) hη hηB v x).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hreal : ∑ j, a j / A * (mRisk (P j) (h j) (v.clip η B hη (hη.trans_le hηB)).1).toReal ≤
      c + ε / 4 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_sum fun j _ =>
      ENNReal.mul_ne_top ENNReal.coe_ne_top (hfinite j)] at h1
    simpa [ENNReal.toReal_mul, hwr] using h1
  have h1 : (∑ j, a j / A * (mRisk (P j) (h j) (v.clip η B hη (hη.trans_le hηB)).1).toReal) =
      (∑ j, a j * (mRisk (P j) (h j) (v.clip η B hη (hη.trans_le hηB)).1).toReal) / A := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, div_le_iff₀ hApos] at hreal
  have h2 := hclip v
  have h3 := hconst (c + ε / 2) (by linarith)
  nlinarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
