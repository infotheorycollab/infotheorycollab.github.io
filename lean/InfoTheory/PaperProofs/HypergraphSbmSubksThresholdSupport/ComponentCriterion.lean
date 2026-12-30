import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.ComponentLaw
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Subcritical
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.LargeDegree

/-! The component-entropy criterion, the unified criterion, and the mutual information for a
large number of communities. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {q d : ℕ}

/-- Signal degree `s = p (a - b)`. -/
noncomputable def signalDegree (d q : ℕ) (a b : ℝ) : ℝ := monoFrac q d * (a - b)

theorem signalDegree_withinDegree (hq : 0 < q) (d : ℕ) (b s : ℝ) :
    signalDegree d q (withinDegree d q b s) b = s := by
  have := (monoFrac_mem hq d).1
  unfold signalDegree withinDegree
  field_simp
  ring

/-- Conditional entropy of the labels given the signal hypergraph, per vertex. -/
noncomputable def signalEntropyRate (d q : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  labelEntropy n q d (signalProb (a / slotDegree n d) (b / slotDegree n d)) 0 / n

/-- **Branching-progeny conditional entropy.** -/
theorem signalEntropyRate_tendsto (hC : PoissonHypertreeLimit d) (hq : 2 ≤ q) (hd : 2 ≤ d)
    {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) :
    Tendsto (signalEntropyRate d q a b) atTop
      (𝓝 (componentFactor d (signalDegree d q a b) * Real.log q)) :=
  signalEntropy_tendsto hC hq hd (sub_pos.mpr hab) (signalProb_rate hd a b)
    ((signalProb_range hd hb hab.le).mono fun _ h => h.2)

theorem componentEntropy_le_liminf (hC : PoissonHypertreeLimit d) (hq : 2 ≤ q) (hd : 2 ≤ d)
    {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) :
    componentFactor d (signalDegree d q a b) * Real.log q ≤
      liminf (entropyRate d q a b) atTop := by
  refine le_liminf_of_forall_eps
    ((entropyRate_bounds hq hd (hb.trans hab.le) hb).mono fun _ h => h.2) fun ε hε => ?_
  filter_upwards [(signalEntropyRate_tendsto hC hq hd hb hab).eventually_const_lt
    (show componentFactor d (signalDegree d q a b) * Real.log q - ε < _ by linarith),
    signalProb_range hd hb hab.le, eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine h1.le.trans ?_
  unfold signalEntropyRate entropyRate
  exact div_le_div_of_nonneg_right (labelEntropy_ge_signal h2.1.1 h2.1.2.1 h2.1.2.2) hn'.le

/-- **Unified criterion.** Either lower bound on the conditional entropy may be used. -/
theorem weakRecovery_of_unified (hC : PoissonHypertreeLimit d) (hq : 2 ≤ q) (hd : 2 ≤ d)
    {a b : ℝ} (hb : 0 < b) (hab : b < a)
    (h : Real.log q < likelihoodRate d q a b +
      max (componentFactor d (signalDegree d q a b) * Real.log q) (localEntropy d q a b)) :
    WeakRecovery d q a b :=
  weakRecovery_of_entropy hq hd (hb.trans hab) hb (h.trans_le (add_le_add le_rfl
    (max_le (componentEntropy_le_liminf hC hq hd hb.le hab)
      (localEntropy_le_liminf hq hd hb hab.le))))

/-- **Component-entropy criterion.** -/
theorem weakRecovery_of_component (hC : PoissonHypertreeLimit d) (hq : 2 ≤ q) (hd : 2 ≤ d)
    {a b : ℝ} (hb : 0 < b) (hab : b < a)
    (h : (1 - componentFactor d (signalDegree d q a b)) * Real.log q < likelihoodRate d q a b) :
    WeakRecovery d q a b := by
  refine weakRecovery_of_unified hC hq hd hb hab ?_
  have := le_max_left (componentFactor d (signalDegree d q a b) * Real.log q) (localEntropy d q a b)
  linarith

/-- The percolation excess `γ(s, d) = (d - 1) s / d - 1 + κ(s, d)`. -/
noncomputable def percolationExcess (d : ℕ) (s : ℝ) : ℝ :=
  ((d - 1 : ℕ) : ℝ) * s / d - 1 + componentFactor d s

theorem mul_binEntropy {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    (b + s) * Real.binEntropy (s / (b + s)) =
      -(s * Real.log (s / (b + s))) - b * Real.log (b / (b + s)) := by
  have h1 : 1 - s / (b + s) = b / (b + s) := by field_simp; ring
  rw [Real.binEntropy, h1, Real.log_inv, Real.log_inv]
  field_simp
  ring

/-- Closed-form lower bound on the likelihood rate. -/
theorem likelihoodRate_ge (hq : 0 < q) (hd : 1 ≤ d) {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    ((d - 1 : ℕ) : ℝ) * s / d * Real.log q - (b + s) / d * Real.binEntropy (s / (b + s)) ≤
      likelihoodRate d q (withinDegree d q b s) b := by
  have hp := (monoFrac_mem hq d).1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 < b + s := by positivity
  set p := monoFrac q d with hpdef
  have hlogp : -Real.log p = ((d - 1 : ℕ) : ℝ) * Real.log q := by
    rw [hpdef, monoFrac, Real.log_inv, Real.log_pow, neg_neg]
  unfold likelihoodRate
  rw [meanDegree_withinDegree hq, ← hpdef]
  set a := withinDegree d q b s with ha
  have hpa : p * a = s + p * b := by rw [ha, withinDegree, ← hpdef]; field_simp; ring
  have ha0 : 0 < a := by rw [ha, withinDegree, ← hpdef]; positivity
  have hpb : 0 < p * b := by positivity
  have h1 : Real.log (a / (b + s)) = Real.log (s + p * b) - Real.log p - Real.log (b + s) := by
    rw [Real.log_div ha0.ne' hc.ne', ← hpa, Real.log_mul hp.ne' ha0.ne']; ring
  have h2 : Real.log s ≤ Real.log (s + p * b) := Real.log_le_log hs (by linarith)
  have h3 : Real.log p + Real.log b ≤ Real.log (s + p * b) := by
    rw [← Real.log_mul hp.ne' hb.ne']; exact Real.log_le_log hpb (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h2 hs.le
  have h5 := mul_le_mul_of_nonneg_left h3 hpb.le
  have h6 := mul_binEntropy hb hs
  rw [Real.log_div hs.ne' hc.ne', Real.log_div hb.ne' hc.ne'] at h6
  rw [le_div_iff₀ hd', hpa, h1, Real.log_div hb.ne' hc.ne']
  have h7 : (((d - 1 : ℕ) : ℝ) * s / d * Real.log q - (b + s) / d *
      Real.binEntropy (s / (b + s))) * d = s * (-Real.log p) -
        (b + s) * Real.binEntropy (s / (b + s)) := by
    rw [hlogp]; field_simp
  rw [h7, h6]
  nlinarith

/-- **Closed-form criterion.** `γ(s, d) log q > (c / d) h(s / c)` suffices. -/
theorem weakRecovery_of_excess (hC : PoissonHypertreeLimit d) (hq : 2 ≤ q) (hd : 2 ≤ d)
    {b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (h : (b + s) / d * Real.binEntropy (s / (b + s)) < percolationExcess d s * Real.log q) :
    WeakRecovery d q (withinDegree d q b s) b := by
  have hq0 : 0 < q := by omega
  have hp := (monoFrac_mem hq0 d).1
  refine weakRecovery_of_component hC hq hd hb ?_ ?_
  · unfold withinDegree
    have : 0 < s / monoFrac q d := by positivity
    linarith
  · rw [signalDegree_withinDegree hq0]
    refine lt_of_lt_of_le ?_ (likelihoodRate_ge hq0 (by omega) hb hs)
    unfold percolationExcess at h
    linarith

/-- Mutual information per vertex, in nats. -/
noncomputable def mutualInfoRate (d q : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  (Real.log (balancedLabelings n q).card -
    labelEntropy n q d (a / slotDegree n d) (b / slotDegree n d)) / n

theorem edges_rate (hq : 0 < q) (hd : 2 ≤ d) {x y : ℕ → ℝ} {α β : ℝ}
    (hx : Tendsto (fun n => slotDegree n d * x n) atTop (𝓝 α))
    (hy : Tendsto (fun n => slotDegree n d * y n) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => modelExp q d (x n) (y n)
      (fun (_ : Fin n → Fin q) G => (G.card : ℝ)) / n) atTop
      (𝓝 ((monoFrac q d * α + (1 - monoFrac q d) * β) / d)) := by
  have hm := avgMono_tendsto (d := d) hq (by omega)
  have h := ((hm.mul hx).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hm).mul hy)).div_const (d : ℝ)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop d, eventually_gt_atTop 0] with n hn hn0
  have hC : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [expected_edges (by omega), if_neg (balancedLabelings_nonempty hq n).card_pos.ne']
  have h1 := slotDegree_mul (d := d) (by omega) hn0
  have h2 : slotDegree n d = d * n.choose d / n := by rw [h1]; field_simp
  rw [h2]
  field_simp

/-- **Mutual information for many communities.** For every `q ≥ 2` the mutual information per
vertex lies, up to `o(1)`, between `(1 - κ) log q - (c/d) h(s/c)` and `(1 - κ) log q`. -/
theorem mutualInfoRate_bounds (hC : PoissonHypertreeLimit d) (hq : 2 ≤ q) (hd : 2 ≤ d)
    {b s : ℝ} (hb : 0 < b) (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (1 - componentFactor d s) * Real.log q - (b + s) / d * Real.binEntropy (s / (b + s)) - ε ≤
        mutualInfoRate d q (withinDegree d q b s) b n ∧
      mutualInfoRate d q (withinDegree d q b s) b n ≤ (1 - componentFactor d s) * Real.log q + ε := by
  have hq0 : 0 < q := by omega
  have hp := (monoFrac_mem hq0 d).1
  have hc : 0 < b + s := by positivity
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set a := withinDegree d q b s with ha
  have hab : b < a := by
    rw [ha, withinDegree]
    have : 0 < s / monoFrac q d := by positivity
    linarith
  have hsig : signalDegree d q a b = s := signalDegree_withinDegree hq0 d b s
  have hH := signalEntropyRate_tendsto hC hq hd hb.le hab
  rw [hsig] at hH
  have hcard := log_card_rate (q := q) hq
  have hrange := signalProb_range (d := d) hd hb.le hab.le
  have hN := slotDegree_tendsto hd
  have hN' (z : ℝ) : Tendsto (fun n => slotDegree n d * (z / slotDegree n d)) atTop (𝓝 z) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    field_simp
  have hEH := edges_rate (q := q) hq0 hd (signalProb_rate hd a b)
    (by simp : Tendsto (fun n => slotDegree n d * (0 : ℝ)) atTop (𝓝 0))
  have hEG := edges_rate (q := q) hq0 hd (hN' a) (hN' b)
  have e1 : (monoFrac q d * (a - b) + (1 - monoFrac q d) * 0) / d = s / d := by
    rw [mul_zero, add_zero]; congr 1
  have e2 : (monoFrac q d * a + (1 - monoFrac q d) * b) / d = (b + s) / d := by
    congr 1; exact meanDegree_withinDegree hq0 d b s
  rw [e1] at hEH
  rw [e2] at hEG
  set θ := s / (b + s) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hc]; linarith
  have hup := (hH.add (hEH.mul_const (-Real.log θ))).add
    ((hEG.sub hEH).mul_const (-Real.log (1 - θ)))
  have hlim := hcard.sub hup
  have hlim' := hcard.sub hH
  have e3 : Real.log q - (componentFactor d s * Real.log q + s / d * -Real.log θ +
      ((b + s) / d - s / d) * -Real.log (1 - θ)) =
      (1 - componentFactor d s) * Real.log q - (b + s) / d * Real.binEntropy θ := by
    have h1 : 1 - θ = b / (b + s) := by rw [hθ]; field_simp; ring
    have h2 := mul_binEntropy hb hs
    rw [← hθ, ← h1] at h2
    have h3 : (b + s) / d * Real.binEntropy θ = ((b + s) * Real.binEntropy θ) / d := by ring
    rw [h3, h2]
    field_simp
    ring
  rw [e3] at hlim
  filter_upwards [hlim.eventually_const_lt (show (1 - componentFactor d s) * Real.log q -
      (b + s) / d * Real.binEntropy θ - ε < _ by linarith),
    hlim'.eventually_lt_const (show Real.log q - componentFactor d s * Real.log q <
      (1 - componentFactor d s) * Real.log q + ε by linarith), hrange, eventually_gt_atTop 0]
    with n h1 h2 h3 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · refine h1.le.trans ?_
    have h4 := labelEntropy_le_signal (n := n) (q := q) (d := d) h3.1.1 h3.1.2.1 h3.1.2.2 hθ0 hθ1
    have h5 := div_le_div_of_nonneg_right h4 hn'.le
    unfold mutualInfoRate signalEntropyRate
    rw [sub_div]
    refine sub_le_sub_left (h5.trans (le_of_eq ?_)) _
    ring
  · refine le_trans ?_ h2.le
    unfold mutualInfoRate signalEntropyRate
    rw [sub_div]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (labelEntropy_ge_signal h3.1.1 h3.1.2.1 h3.1.2.2) hn'.le) _

theorem liminf_limsup_mem {f : ℕ → ℝ} {lo hi : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, lo - ε ≤ f n ∧ f n ≤ hi + ε) :
    (lo ≤ liminf f atTop ∧ liminf f atTop ≤ hi) ∧ lo ≤ limsup f atTop ∧ limsup f atTop ≤ hi := by
  have hu : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le ((h 1 one_pos).mono fun _ h => h.2)
  have hl : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge ((h 1 one_pos).mono fun _ h => h.1)
  have h1 : lo ≤ liminf f atTop := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [← sub_le_iff_le_add]
    exact le_liminf_of_le hu.isCoboundedUnder_ge ((h ε hε).mono fun _ h => h.1)
  have h2 : limsup f atTop ≤ hi := le_of_forall_pos_le_add fun ε hε =>
    limsup_le_of_le hl.isCoboundedUnder_le ((h ε hε).mono fun _ h => h.2)
  have h3 : liminf f atTop ≤ limsup f atTop := liminf_le_limsup hu hl
  exact ⟨⟨h1, h3.trans h2⟩, h1.trans h3, h2⟩

/-- **Large-`q` mutual information.** Both the lower and the upper limit in `n` of
`I(σ; G) / (n log q)` tend to `1 - κ(s, d)` as `q → ∞`. -/
theorem mutualInfo_large_q (hC : PoissonHypertreeLimit d) (hd : 2 ≤ d) {b s : ℝ} (hb : 0 < b)
    (hs : 0 < s) :
    Tendsto (fun q : ℕ => liminf (fun n => mutualInfoRate d q (withinDegree d q b s) b n /
      Real.log q) atTop) atTop (𝓝 (1 - componentFactor d s)) ∧
    Tendsto (fun q : ℕ => limsup (fun n => mutualInfoRate d q (withinDegree d q b s) b n /
      Real.log q) atTop) atTop (𝓝 (1 - componentFactor d s)) := by
  set D := (b + s) / d * Real.binEntropy (s / (b + s)) with hD
  set l := 1 - componentFactor d s
  have hlog : Tendsto (fun q : ℕ => Real.log q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun q : ℕ => l - D / Real.log q) atTop (𝓝 l) := by
    have := (tendsto_const_nhds (x := l)).sub ((tendsto_const_nhds (x := D)).div_atTop hlog)
    simpa using this
  have hmem : ∀ᶠ q : ℕ in atTop,
      (l - D / Real.log q ≤ liminf (fun n => mutualInfoRate d q (withinDegree d q b s) b n /
          Real.log q) atTop ∧
        liminf (fun n => mutualInfoRate d q (withinDegree d q b s) b n / Real.log q) atTop ≤ l) ∧
      l - D / Real.log q ≤ limsup (fun n => mutualInfoRate d q (withinDegree d q b s) b n /
          Real.log q) atTop ∧
        limsup (fun n => mutualInfoRate d q (withinDegree d q b s) b n / Real.log q) atTop ≤ l :=
      by
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    refine liminf_limsup_mem (f := fun n => mutualInfoRate d q (withinDegree d q b s) b n /
      Real.log q) (lo := l - D / Real.log q) (hi := l) fun ε hε => ?_
    filter_upwards [mutualInfoRate_bounds hC hq hd hb hs (mul_pos hε hlogq)] with n hn
    constructor
    · rw [le_div_iff₀ hlogq]
      refine le_trans (le_of_eq ?_) hn.1
      change (l - D / Real.log q - ε) * Real.log q = l * Real.log q - D - ε * Real.log q
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hlogq.ne']
    · rw [div_le_iff₀ hlogq]
      refine hn.2.trans (le_of_eq (by ring))
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (hmem.mono fun _ h => h.1.1) (hmem.mono fun _ h => h.1.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (hmem.mono fun _ h => h.2.1) (hmem.mono fun _ h => h.2.2)⟩

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
