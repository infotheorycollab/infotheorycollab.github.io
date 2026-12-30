import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.MixtureDivergence
import Mathlib.Probability.Distributions.Poisson.Basic

/-! Exact decomposition of the relative entropy to the null hypergraph and its rate. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q d : ℕ}

/-- Marginal law of the hypergraph. -/
noncomputable def graphLaw (q d : ℕ) (x y : ℝ) (G : Hypergraph n) : ℝ :=
  ∑ σ : Fin n → Fin q, jointLaw d x y G σ

/-- Relative entropy `D(P_G ‖ Q)` to the null hypergraph with edge probability `z`. -/
noncomputable def nullDivergence (n q d : ℕ) (x y z : ℝ) : ℝ :=
  ∑ G ∈ (slots n d).powerset,
    graphLaw q d x y G * Real.log (graphLaw q d x y G / edgeWeight (slots n d) (fun _ => z) G)

/-- Mean degree parameter `c = p a + (1 - p) b`. -/
noncomputable def meanDegree (d q : ℕ) (a b : ℝ) : ℝ := monoFrac q d * a + (1 - monoFrac q d) * b

/-- The likelihood rate `L(d, q, a, b)`. -/
noncomputable def likelihoodRate (d q : ℕ) (a b : ℝ) : ℝ :=
  (monoFrac q d * a * Real.log (a / meanDegree d q a b) +
    (1 - monoFrac q d) * b * Real.log (b / meanDegree d q a b)) / d

/-- Average number of monochromatic slots. -/
noncomputable def avgMono (n q d : ℕ) : ℝ :=
  (∑ σ ∈ balancedLabelings n q, ∑ r, ((classSize σ r).choose d : ℝ)) / (balancedLabelings n q).card

theorem sum_edge_kl (hd : 1 ≤ d) (x y z : ℝ) (σ : Fin n → Fin q) :
    ∑ e ∈ slots n d, bernoulliKL (edgeProb x y σ e) z =
      (∑ r, ((classSize σ r).choose d : ℝ)) * bernoulliKL x z +
        ((n.choose d : ℝ) - ∑ r, ((classSize σ r).choose d : ℝ)) * bernoulliKL y z := by
  have h1 : ∀ e ∈ slots n d, bernoulliKL (edgeProb x y σ e) z =
      if Monochromatic σ e then bernoulliKL x z else bernoulliKL y z := by
    intro e _; unfold edgeProb; split_ifs <;> rfl
  have h2 : (((slots n d).filter fun e => Monochromatic σ e).card : ℝ) =
      ∑ r, ((classSize σ r).choose d : ℝ) := by
    have := mono_slots_card hd σ
    unfold monoCount at this
    rw [this]; push_cast; rfl
  have h3 := Finset.card_filter_add_card_filter_not (s := slots n d) (fun e => Monochromatic σ e)
  have h4 : (slots n d).card = n.choose d := by simp [slots, Finset.card_powersetCard]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul, h2]
  congr 2
  rw [← h2, eq_sub_iff_add_eq, add_comm]
  exact_mod_cast h3.trans h4

/-- Exact finite decomposition of the relative entropy. -/
theorem nullDivergence_eq (hq : 0 < q) (hd : 1 ≤ d) {x y z : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) (hy1 : y < 1) (hz : 0 < z) (hz1 : z < 1) :
    nullDivergence n q d x y z =
      avgMono n q d * bernoulliKL x z + ((n.choose d : ℝ) - avgMono n q d) * bernoulliKL y z -
        Real.log (balancedLabelings n q).card + labelEntropy n q d x y := by
  have hΩ : (0 : ℝ) < (balancedLabelings n q).card := by
    exact_mod_cast (balancedLabelings_nonempty hq n).card_pos
  have hp (σ : Fin n → Fin q) (e : Finset (Fin n)) :
      0 < edgeProb x y σ e ∧ edgeProb x y σ e < 1 := by
    unfold edgeProb; split_ifs <;> constructor <;> assumption
  let Q (G : Hypergraph n) : ℝ := edgeWeight (slots n d) (fun _ => z) G
  have h1 : modelExp q d x y (fun (σ : Fin n → Fin q) G => Real.log (condLaw d x y σ G / Q G)) =
      avgMono n q d * bernoulliKL x z +
        ((n.choose d : ℝ) - avgMono n q d) * bernoulliKL y z := by
    unfold modelExp condLaw
    have : ∀ σ ∈ balancedLabelings n q, edgeExp (slots n d) (edgeProb x y σ)
        (fun G => Real.log (edgeWeight (slots n d) (edgeProb x y σ) G / Q G)) =
        (∑ r, ((classSize σ r).choose d : ℝ)) * bernoulliKL x z +
        ((n.choose d : ℝ) - ∑ r, ((classSize σ r).choose d : ℝ)) * bernoulliKL y z := by
      intro σ _
      rw [product_kl _ (fun e _ => (hp σ e).1) (fun e _ => (hp σ e).2) (fun _ _ => hz)
        (fun _ _ => hz1), sum_edge_kl hd]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold avgMono
    field_simp
  rw [← h1, modelExp_eq_sum]
  unfold nullDivergence labelEntropy
  have h2 : Real.log (balancedLabelings n q).card = ∑ G ∈ (slots n d).powerset,
      graphLaw q d x y G * Real.log (balancedLabelings n q).card := by
    rw [← Finset.sum_mul]
    unfold graphLaw
    rw [jointLaw_total hq, one_mul]
  rw [h2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hG' := Finset.mem_powerset.mp hG
  have hQ : 0 < Q G := edgeWeight_pos (fun _ _ => hz) (fun _ _ => hz1) hG'
  have hJ := fun σ => jointLaw_nonneg (q := q) hx.le hx1.le hy.le hy1.le hG' σ
  set m := graphLaw q d x y G with hm
  have hterm (σ : Fin n → Fin q) : jointLaw d x y G σ * Real.log (condLaw d x y σ G / Q G) =
      jointLaw d x y G σ * (Real.log (balancedLabelings n q).card - Real.log (Q G)) -
        Real.negMulLog (jointLaw d x y G σ) := by
    rcases (hJ σ).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have hb : Balanced σ := by
      by_contra hb; simp [jointLaw, hb] at h0
    have hc : condLaw d x y σ G = (balancedLabelings n q).card * jointLaw d x y G σ := by
      rw [jointLaw, if_pos hb]; field_simp
    rw [hc, Real.log_div (by positivity) hQ.ne', Real.log_mul hΩ.ne' h0.ne', Real.negMulLog]
    ring
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change m * Real.log (m / Q G) = m * _ - _ - _ + weightEntropy _
  unfold weightEntropy
  change _ = _ - _ - _ + (_ - Real.negMulLog m)
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun σ _ => hJ σ
  rcases hm0.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [Real.log_div h0.ne' hQ.ne', Real.negMulLog]
    ring

/-- The fraction of monochromatic slots is uniformly close to `p`. -/
theorem monoFrac_uniform (hq : 0 < q) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ σ : Fin n → Fin q, Balanced σ →
      |(∑ r, ((classSize σ r).choose d : ℝ)) / n.choose d - monoFrac q d| ≤ ε := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := uniform_of_nearBalanced hq (f := fun n m => ((m.choose d : ℝ)) / n.choose d)
    (L := (1 / (q : ℝ)) ^ d) (fun ν hν => by
      have h1 := hν.div_tendsto hq
      exact choose_ratio d (tendsto_atTop_of_div (by positivity) h1) tendsto_id h1)
    (show 0 < ε / q by positivity)
  filter_upwards [h] with n hn σ hσ
  have h1 : monoFrac q d = ∑ _r : Fin q, (1 / (q : ℝ)) ^ d := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [monoFrac_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [h1, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _r : Fin q, ε / q :=
        Finset.sum_le_sum fun r _ => (hn _ (balanced_classSize hσ r)).le
    _ = ε := by simp; field_simp

theorem avgMono_tendsto (hq : 0 < q) (hd : 1 ≤ d) :
    Tendsto (fun n => avgMono n q d / n.choose d) atTop (𝓝 (monoFrac q d)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [monoFrac_uniform hq hd (half_pos hε)] with n hn
  have hΩ : (0 : ℝ) < (balancedLabelings n q).card := by
    exact_mod_cast (balancedLabelings_nonempty hq n).card_pos
  have h1 : avgMono n q d / n.choose d - monoFrac q d = (∑ σ ∈ balancedLabelings n q,
      ((∑ r, ((classSize σ r).choose d : ℝ)) / n.choose d - monoFrac q d)) /
        (balancedLabelings n q).card := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
    unfold avgMono
    field_simp
  rw [Real.dist_eq, h1, abs_div, abs_of_pos hΩ, div_lt_iff₀ hΩ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc _ ≤ ∑ _σ ∈ balancedLabelings n q, ε / 2 :=
        Finset.sum_le_sum fun σ hσ => hn σ (by simpa [balancedLabelings] using hσ)
    _ = ε / 2 * (balancedLabelings n q).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ < _ := by nlinarith

/-- `n⁻¹ log |Ω| → log q`. -/
theorem log_card_rate (hq : 2 ≤ q) :
    Tendsto (fun n => Real.log (balancedLabelings n q).card / n) atTop (𝓝 (Real.log q)) := by
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hup : ∀ᶠ n : ℕ in atTop, Real.log (balancedLabelings n q).card / n ≤ Real.log q := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by exact_mod_cast hn), mul_comm]
    exact log_card_balanced_le hq0 n
  have hlow : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.log q - ε ≤ Real.log (balancedLabelings n q).card / n := by
    intro ε hε
    -- the box sums with `a = b` tend to `log q`
    let m : ℝ := monoFrac q 2 * 1
    have hbox (J : ℕ) : (∑ τ ∈ profileBox q J, (∏ r : Fin q,
        poissonWeight (monoFrac q 2 * if r.val = 0 then 1 else 1) (τ r)) *
          softmaxEntropy (fun r => (τ r : ℝ) * Real.log (1 / 1))) =
        (∑ t ∈ Finset.range (J + 1), poissonWeight m t) ^ q * Real.log q := by
      have h1 : ∀ τ : Fin q → ℕ, softmaxEntropy (fun r => (τ r : ℝ) * Real.log (1 / 1)) =
          Real.log q := by
        intro τ
        unfold softmaxEntropy softmax
        simp only [div_one, Real.log_one, mul_zero, Real.exp_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [Real.negMulLog, one_div, Real.log_inv]; field_simp
      simp only [h1, ite_self]
      rw [← Finset.sum_mul, profileBox,
        ← Finset.prod_univ_sum (fun _ : Fin q => Finset.range (J + 1)) fun _ t => poissonWeight m t]
      simp
    have hsum : Tendsto (fun J => (∑ t ∈ Finset.range (J + 1), poissonWeight m t) ^ q *
        Real.log q) atTop (𝓝 (1 ^ q * Real.log q)) := by
      have hm : 0 ≤ m := by simp only [m, monoFrac]; positivity
      have h2 := ProbabilityTheory.hasSum_one_poissonMeasure ⟨m, hm⟩
      have h3 := h2.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      exact (h3.pow q).mul_const _
    rw [one_pow, one_mul] at hsum
    obtain ⟨J, hJ⟩ := (hsum.eventually (lt_mem_nhds
      (show Real.log q - ε / 2 < Real.log q by linarith))).exists
    filter_upwards [box_entropy_bound hq le_rfl one_pos le_rfl J (half_pos hε),
      (sparse_prob le_rfl 1).2.1 zero_le_one, eventually_gt_atTop 0] with n h hx hn
    rw [hbox J] at h
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    refine le_trans ?_ (h.trans (labelEntropy_le_log_card hq0 hx.1 hx.2.le hx.1 hx.2.le))
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hup, hlow (ε / 2) (half_pos hε)] with n h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem bernoulliKL_rate (hd : 2 ≤ d) {x c : ℝ} (hx : 0 < x) (_hc : 0 < c) :
    Tendsto (fun n => slotDegree n d *
      bernoulliKL (x / slotDegree n d) (c / slotDegree n d)) atTop
      (𝓝 (x * Real.log (x / c) + (c - x))) := by
  have hN := slotDegree_tendsto hd
  have h1 (t : ℝ) : Tendsto (fun n => slotDegree n d * Real.log (1 - t / slotDegree n d)) atTop
      (𝓝 (-t)) := by
    refine ((Real.tendsto_mul_log_one_add_div_atTop (-t)).comp hN).congr fun n => ?_
    simp only [Function.comp_apply, neg_div, sub_eq_add_neg]
  have h2 : Tendsto (fun n => 1 - x / slotDegree n d) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hN)
  have h3 := (tendsto_const_nhds (x := x * Real.log (x / c))).add (h2.mul ((h1 x).sub (h1 c)))
  rw [show x * Real.log (x / c) + (1 - 0) * (-x - -c) = x * Real.log (x / c) + (c - x) by ring]
    at h3
  refine h3.congr' ?_
  filter_upwards [hN.eventually_gt_atTop x, hN.eventually_gt_atTop c] with n hnx hnc
  have hn : 0 < slotDegree n d := hx.trans hnx
  have e1 : (0 : ℝ) < 1 - x / slotDegree n d := sub_pos.mpr ((div_lt_one hn).mpr hnx)
  have e2 : (0 : ℝ) < 1 - c / slotDegree n d := sub_pos.mpr ((div_lt_one hn).mpr hnc)
  unfold bernoulliKL
  rw [Real.log_div e1.ne' e2.ne', div_div_div_cancel_right₀ hn.ne']
  field_simp

theorem slotDegree_mul (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    (d : ℝ) * n.choose d = n * slotDegree n d := by
  have := Nat.add_one_mul_choose_eq (n - 1) (d - 1)
  rw [show n - 1 + 1 = n by omega, show d - 1 + 1 = d by omega] at this
  unfold slotDegree
  rw [mul_comm]
  exact_mod_cast this.symm

/-- Per-vertex relative entropy to the null model with the same mean degree. -/
noncomputable def divergenceRate (d q : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  nullDivergence n q d (a / slotDegree n d) (b / slotDegree n d)
    (meanDegree d q a b / slotDegree n d) / n

theorem monoFrac_mem (hq : 0 < q) (d : ℕ) : 0 < monoFrac q d ∧ monoFrac q d ≤ 1 := by
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold monoFrac
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ h1)⟩

theorem meanDegree_pos (hq : 0 < q) (d : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < meanDegree d q a b := by
  obtain ⟨h1, h2⟩ := monoFrac_mem hq d
  unfold meanDegree
  have := mul_nonneg (sub_nonneg.mpr h2) hb.le
  positivity

/-- **Relative-entropy decomposition.**
`n⁻¹ D(P_G ‖ Q) = L - log q + n⁻¹ H(σ | G) + o(1)`. -/
theorem divergence_decomposition (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => divergenceRate d q a b n - entropyRate d q a b n) atTop
      (𝓝 (likelihoodRate d q a b - Real.log q)) := by
  have hq0 : 0 < q := by omega
  have hc := meanDegree_pos hq0 d ha hb
  set c := meanDegree d q a b with hcdef
  set p := monoFrac q d with hp
  have hm := avgMono_tendsto (d := d) hq0 (by omega)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hlim := ((hm.mul (bernoulliKL_rate hd ha hc)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hm).mul (bernoulliKL_rate hd hb hc))).div_const
      (d : ℝ) |>.sub (log_card_rate hq)
  have hval : (p * (a * Real.log (a / c) + (c - a)) + (1 - p) * (b * Real.log (b / c) + (c - b))) /
      d - Real.log q = likelihoodRate d q a b - Real.log q := by
    unfold likelihoodRate
    rw [← hcdef, ← hp]
    congr 2
    rw [hcdef, meanDegree, ← hp]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  have hN := slotDegree_tendsto hd
  filter_upwards [(sparse_prob hd a).2.1 ha.le, (sparse_prob hd b).2.1 hb.le,
    (sparse_prob hd c).2.1 hc.le, (sparse_prob hd a).2.2 ha, (sparse_prob hd b).2.2 hb,
    (sparse_prob hd c).2.2 hc, eventually_ge_atTop d] with n ha1 hb1 hc1 ha2 hb2 hc2 hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hch : (n.choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have hs := slotDegree_mul (d := d) (by omega) (show 1 ≤ n by omega)
  have hs' : slotDegree n d = d * n.choose d / n := by rw [hs]; field_simp
  unfold divergenceRate entropyRate
  rw [← hcdef, nullDivergence_eq hq0 (by omega) ha2 ha1.2 hb2 hb1.2 hc2 hc1.2]
  generalize bernoulliKL (a / slotDegree n d) _ = A
  generalize bernoulliKL (b / slotDegree n d) _ = B
  rw [hs']
  field_simp
  ring

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
