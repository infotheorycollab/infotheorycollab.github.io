import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.LocalPosterior
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.LiminfLimsup

/-! Theorem: the conditional entropy of the labels given the hypergraph is at least
the local posterior entropy with a revealed neighbourhood. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q d : ℕ}

/-- Fraction `p = q^{-(d-1)}` of monochromatic slots. -/
noncomputable def monoFrac (q d : ℕ) : ℝ := ((q : ℝ) ^ (d - 1))⁻¹

theorem monoFrac_eq (q d : ℕ) : monoFrac q d = (1 / (q : ℝ)) ^ (d - 1) := by
  rw [monoFrac, one_div, inv_pow]

/-- Posterior entropy with a revealed Poisson neighbourhood (color `0` is the true one). -/
noncomputable def localEntropy (d q : ℕ) (a b : ℝ) : ℝ :=
  ∑' τ : Fin q → ℕ, (∏ r, poissonWeight (monoFrac q d * if r.val = 0 then a else b) (τ r)) *
    softmaxEntropy (fun r => (τ r : ℝ) * Real.log (a / b))

theorem modelExp_ge_of_forall (hq : 0 < q) {x y B : ℝ}
    {F : (Fin n → Fin q) → Hypergraph n → ℝ}
    (h : ∀ σ, Balanced σ → B ≤ edgeExp (slots n d) (edgeProb x y σ) (F σ)) :
    B ≤ modelExp q d x y F := by
  have hpos : (0 : ℝ) < (balancedLabelings n q).card := by
    exact_mod_cast (balancedLabelings_nonempty hq n).card_pos
  unfold modelExp
  rw [le_div_iff₀ hpos]
  calc _ = ∑ _σ ∈ balancedLabelings n q, B := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun σ hσ => h σ (by simpa [balancedLabelings] using hσ)

theorem modelExp_const (hq : 0 < q) (x y c : ℝ) :
    modelExp q d x y (fun (_ : Fin n → Fin q) _ => c) = c := by
  have hpos : (0 : ℝ) < (balancedLabelings n q).card := by
    exact_mod_cast (balancedLabelings_nonempty hq n).card_pos
  unfold modelExp
  simp only [edgeExp_const, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem labelEntropy_nonneg {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ labelEntropy n q d x y :=
  Finset.sum_nonneg fun _ hG => weightEntropy_nonneg
    (jointLaw_nonneg hx hx1 hy hy1 (Finset.mem_powerset.mp hG))

theorem jointLaw_total (hq : 0 < q) (x y : ℝ) :
    ∑ G ∈ (slots n d).powerset, ∑ σ, jointLaw (q := q) d x y G σ = 1 := by
  have := modelExp_eq_sum (n := n) (q := q) (d := d) x y (fun _ _ => 1)
  rw [modelExp_const hq] at this
  simpa using this.symm

/-- `H(σ | G) ≤ log |Ω|`. -/
theorem labelEntropy_le_log_card (hq : 0 < q) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    labelEntropy n q d x y ≤ Real.log (balancedLabelings n q).card := by
  calc labelEntropy n q d x y ≤ ∑ G ∈ (slots n d).powerset,
        (∑ σ, jointLaw (q := q) d x y G σ) * Real.log (balancedLabelings n q).card :=
        Finset.sum_le_sum fun G hG => weightEntropy_le_log_card
          (jointLaw_nonneg hx hx1 hy hy1 (Finset.mem_powerset.mp hG)) _
          (balancedLabelings_nonempty hq n) fun σ hσ => by
            have : ¬ Balanced σ := by simpa [balancedLabelings] using hσ
            simp [jointLaw, this]
    _ = _ := by rw [← Finset.sum_mul, jointLaw_total hq, one_mul]

theorem log_card_balanced_le (hq : 0 < q) (n : ℕ) :
    Real.log (balancedLabelings n q).card ≤ n * Real.log q := by
  have h1 : (balancedLabelings n q).card ≤ q ^ n := by
    refine (Finset.card_le_univ _).trans_eq ?_
    simp
  have h2 : (0 : ℝ) < (balancedLabelings n q).card := by
    exact_mod_cast (balancedLabelings_nonempty hq n).card_pos
  rw [← Real.log_pow]
  exact Real.log_le_log h2 (by exact_mod_cast h1)

/-- Edge probabilities `x / N`. -/
theorem sparse_prob (hd : 2 ≤ d) (x : ℝ) :
    Tendsto (fun n => slotDegree n d * (x / slotDegree n d)) atTop (𝓝 x) ∧
      (0 ≤ x → ∀ᶠ n in atTop, 0 ≤ x / slotDegree n d ∧ x / slotDegree n d < 1) ∧
      (0 < x → ∀ᶠ n in atTop, 0 < x / slotDegree n d) := by
  have hN := slotDegree_tendsto hd
  refine ⟨tendsto_const_nhds.congr' ?_, fun hx => ?_, fun hx => ?_⟩
  · filter_upwards [hN.eventually_gt_atTop 0] with n hn
    field_simp
  · filter_upwards [hN.eventually_gt_atTop 0, hN.eventually_gt_atTop x] with n hn hn'
    exact ⟨div_nonneg hx hn.le, (div_lt_one hn).mpr hn'⟩
  · filter_upwards [hN.eventually_gt_atTop 0] with n hn
    exact div_pos hx hn

/-- Truncated surprise of the label of `v`. -/
noncomputable def truncSurprise (ρ : ℝ) (J : ℕ) (v : Fin n) (σ : Fin n → Fin q)
    (G : Hypergraph n) : ℝ :=
  ∑ τ ∈ profileBox q J, localSurprise ρ τ (σ v) * if profile σ G v = τ then 1 else 0

theorem truncSurprise_eq (ρ : ℝ) (J : ℕ) (v : Fin n) (σ : Fin n → Fin q) (G : Hypergraph n) :
    truncSurprise ρ J v σ G =
      if profile σ G v ∈ profileBox q J then localSurprise ρ (profile σ G v) (σ v) else 0 := by
  unfold truncSurprise
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

private theorem final_arith {L ε δ e n R H : ℝ} (hε : e = ε / 5) (he : 0 < e) (hδ : 0 < δ)
    (hδL : δ * L ≤ e) (hn : 0 ≤ n) (hR : (1 - δ) * n ≤ R) (hH : 0 ≤ H)
    (h : R * (L - 3 * e) ≤ H) : (L - ε) * n ≤ H := by
  have hε' : ε = 5 * e := by rw [hε]; ring
  subst hε'
  rcases le_total 0 (L - 3 * e) with h0 | h0
  · refine le_trans (le_trans ?_ (mul_le_mul_of_nonneg_right hR h0)) h
    have h1 : L - 5 * e ≤ (1 - δ) * (L - 3 * e) := by
      have : 0 ≤ δ * e := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right h1 hn
    linarith
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn) hH

set_option maxHeartbeats 1000000 in
/-- Finite-box form of the entropy bound. -/
theorem box_entropy_bound (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((∑ τ ∈ profileBox q J, (∏ r : Fin q,
        poissonWeight (monoFrac q d * if r.val = 0 then a else b) (τ r)) *
          softmaxEntropy (fun r => (τ r : ℝ) * Real.log (a / b))) - ε) * n ≤
        labelEntropy n q d (a / slotDegree n d) (b / slotDegree n d) := by
  classical
  have ha : 0 < a := hb.trans_le hab
  have hq0 : 0 < q := by omega
  let t0 : Fin q := ⟨0, hq0⟩
  set p := monoFrac q d with hp
  have hp0 : 0 < p := by rw [hp, monoFrac]; positivity
  set L := ∑ τ ∈ profileBox q J, (∏ r : Fin q,
    poissonWeight (p * if r.val = 0 then a else b) (τ r)) *
      softmaxEntropy (fun r => (τ r : ℝ) * Real.log (a / b)) with hL
  have hLt (t : Fin q) : L = ∑ τ ∈ profileBox q J, poissonProfile (p * a) (p * b) t τ *
      localSurprise (a / b) τ t := by
    have hab' : a / b = p * a / (p * b) := by field_simp
    have hsym := box_symm J (p * a) (p * b) (fun t τ => localSurprise (a / b) τ t)
      (fun π t τ => by
        unfold localSurprise
        rw [← Equiv.sum_comp π (fun r => (a / b) ^ τ r)]; rfl) t t0
    rw [hsym, hL, hab', box_surprise_eq_entropy hq0 J (by positivity) (by positivity)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    unfold poissonProfile
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1
    by_cases hr : r = t0
    · rw [if_pos hr, if_pos (by rw [hr])]
    · rw [if_neg hr, if_neg (fun h => hr (Fin.ext h))]
  have hpois0 (m : ℝ) (hm : 0 ≤ m) (t : ℕ) : 0 ≤ poissonWeight m t := by
    unfold poissonWeight; positivity
  have hL0 : 0 ≤ L := by
    rw [hLt t0]
    refine Finset.sum_nonneg fun τ _ => mul_nonneg (Finset.prod_nonneg fun r _ => ?_)
      (localSurprise_nonneg (by positivity) _ _)
    exact hpois0 _ (by split_ifs <;> positivity) _
  -- constants
  set ε' := ε / 5 with hε'
  have hε'0 : 0 < ε' := by positivity
  set δ := min 1 (ε' / (L + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδL : δ * L ≤ ε' := by
    calc δ * L ≤ ε' / (L + 1) * (L + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) hL0 (by positivity)
      _ = ε' := by field_simp
  set c := Real.exp (-ε') with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := by rw [hc, Real.exp_lt_one_iff]; linarith
  set C := Real.log (q * (a / b + 1) ^ J) with hC
  have hC0 : 0 ≤ C := by
    refine Real.log_nonneg (one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ ?_))
    · exact_mod_cast hq0
    · have : 0 < a / b := by positivity
      linarith
  -- limits
  let x (n : ℕ) : ℝ := a / slotDegree n d
  let y (n : ℕ) : ℝ := b / slotDegree n d
  obtain ⟨hx, hx01, hxpos⟩ := sparse_prob hd a
  obtain ⟨hy, hy01, hypos⟩ := sparse_prob hd b
  have hx01 := hx01 ha.le
  have hy01 := hy01 hb.le
  have hxpos := hxpos ha
  have hypos := hypos hb
  have hN := slotDegree_tendsto hd
  let ρ (n : ℕ) : ℝ := x n * (1 - y n) / (y n * (1 - x n))
  have hz (z : ℝ) : Tendsto (fun n => z / slotDegree n d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hρ : Tendsto ρ atTop (𝓝 (a / b)) := by
    have h1 : Tendsto (fun n => a / b * ((1 - y n) / (1 - x n))) atTop
        (𝓝 (a / b * ((1 - 0) / (1 - 0)))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub (hz b)).div
        (tendsto_const_nhds.sub (hz a)) (by norm_num))
    rw [sub_zero, div_one, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0, hx01] with n hn hxn
    have : (1 : ℝ) - x n ≠ 0 := by simp only [x]; linarith [hxn.2]
    simp only [ρ, x, y] at *
    field_simp
  have hbad := reservoir_bad_tendsto hq hd ha.le hb.le hx hy hx01 hy01 hδ0 hδ1 hc0.le hc1 1
  have hbadC := hbad.const_mul C
  rw [mul_zero] at hbadC
  -- uniform convergence of the truncated surprise
  have hmain : ∀ t : Fin q, ∀ᶠ n : ℕ in atTop, ∀ m : Fin q → ℕ, (∀ r, |(q : ℝ) * m r - n| ≤ q) →
      |(∑ τ ∈ profileBox q J, localSurprise (ρ n) τ t * profileProb d (x n) (y n) m t τ) - L| <
        ε' := by
    intro t
    refine uniform_of_nearBalanced_pi hq0 (f := fun n m => ∑ τ ∈ profileBox q J,
      localSurprise (ρ n) τ t * profileProb d (x n) (y n) m t τ) (fun ν hν => ?_) hε'0
    rw [hLt t]
    refine tendsto_finsetSum _ fun τ _ => ?_
    rw [mul_comm (poissonProfile _ _ _ _)]
    refine Tendsto.mul ?_ ?_
    · unfold localSurprise
      have hab0 : 0 < a / b := by positivity
      refine ((tendsto_finsetSum _ fun r _ => hρ.pow (τ r)).div (hρ.pow (τ t))
        (pow_pos hab0 _).ne').log ?_
      exact (div_pos (Finset.sum_pos (fun r _ => pow_pos hab0 _) ⟨t, mem_univ _⟩)
        (pow_pos hab0 _)).ne'
    · have h := profileProb_tendsto hq0 hd hx hy hν t τ
      rw [← monoFrac_eq, ← hp] at h
      convert h using 2
      unfold poissonProfile
      refine Finset.prod_congr rfl fun r _ => ?_
      split_ifs <;> rw [mul_comm]
  filter_upwards [eventually_all.mpr hmain, hx01, hy01, hxpos, hypos,
    hbadC.eventually_lt_const hε'0, hρ.eventually_le_const (show a / b < a / b + 1 by linarith),
    hN.eventually_gt_atTop 0] with n h1 hxn hyn hxn0 hyn0 h2 hρn hNn
  set R := firstVertices n ⌊δ * n⌋₊
  have hab1 : y n ≤ x n := by
    simp only [x, y]; exact div_le_div_of_nonneg_right hab hNn.le
  have hρ1 : 1 ≤ ρ n := by
    have h3 : 0 < y n * (1 - x n) := mul_pos hyn0 (by simp only [x]; linarith [hxn.2])
    simp only [ρ]
    rw [one_le_div h3]
    nlinarith
  have hρ0 : 0 < ρ n := by linarith
  let bad (σ : Fin n → Fin q) (G : Hypergraph n) : ℝ := if ReservoirGood R c 1 σ G then 0 else 1
  have hT0 (v : Fin n) (σ : Fin n → Fin q) (G : Hypergraph n) :
      0 ≤ truncSurprise (ρ n) J v σ G ∧ truncSurprise (ρ n) J v σ G ≤ C := by
    rw [truncSurprise_eq]
    split_ifs with h
    · refine ⟨localSurprise_nonneg hρ0 _ _,
        (localSurprise_le hρ1 (mem_profileBox.mp h) _).trans ?_⟩
      refine Real.log_le_log (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρn _) (Nat.cast_nonneg _)
    · exact ⟨le_rfl, hC0⟩
  have hlow := labelEntropy_ge (n := n) (q := q) (d := d) hxn0.le hxn.2.le hyn0.le hyn.2.le
    (fun G => univ \ isolated R G) (fun _ => (univ \ R).image fun v => {v})
    (fun G b hb => by
      simp only [Finset.mem_image, Finset.mem_sdiff, mem_univ, true_and] at hb
      obtain ⟨v, hv, rfl⟩ := hb
      intro w hw
      rw [Finset.mem_singleton] at hw
      simp only [isolated, Finset.mem_sdiff, mem_univ, true_and, Finset.mem_filter, not_and]
      exact fun h => absurd (hw ▸ h) hv)
    (fun G => by
      intro b hb b' hb' hne
      simp only [Finset.coe_image, Set.mem_image] at hb hb'
      obtain ⟨v, -, rfl⟩ := hb
      obtain ⟨w, -, rfl⟩ := hb'
      exact Finset.disjoint_singleton.mpr fun h => hne (by rw [h]))
  have hpt : modelExp q d (x n) (y n) (fun σ G => ∑ v ∈ univ \ R,
      ((-ε') + (truncSurprise (ρ n) J v σ G + (-C) * bad σ G))) ≤
      labelEntropy n q d (x n) (y n) := by
    refine le_trans (modelExp_mono hxn0.le hxn.2.le hyn0.le hyn.2.le fun σ G hG hσ h0 => ?_) hlow
    rw [Finset.sum_image (fun v _ w _ h => Finset.singleton_injective h)]
    refine Finset.sum_le_sum fun v hv => ?_
    have hvR : v ∉ R := (Finset.mem_sdiff.mp hv).2
    by_cases hg : ReservoirGood R c 1 σ G
    · simp only [bad, if_pos hg, mul_zero, add_zero]
      refine le_trans ?_ (vertex_log_ge hxn0 hxn.2 hyn0 hyn.2 hd hG h0 hvR hc0 hc1.le hg)
      rw [hc, Real.log_exp]
      refine add_le_add le_rfl ?_
      rw [truncSurprise_eq]
      split_ifs
      · exact le_rfl
      · exact localSurprise_nonneg hρ0 _ _
    · simp only [bad, if_neg hg, mul_one]
      refine le_trans ?_ (block_log_nonneg hxn0.le hxn.2.le hyn0.le hyn.2.le hG h0 _ _)
      linarith [(hT0 v σ G).2]
  rw [modelExp_sum] at hpt
  have hterm (v : Fin n) : L - 3 * ε' ≤ modelExp q d (x n) (y n) (fun σ G =>
      (-ε') + (truncSurprise (ρ n) J v σ G + (-C) * bad σ G)) := by
    rw [modelExp_add (F := fun _ _ => -ε')
      (F' := fun σ G => truncSurprise (ρ n) J v σ G + (-C) * bad σ G),
      modelExp_add (F := fun σ G => truncSurprise (ρ n) J v σ G) (F' := fun σ G => (-C) * bad σ G),
      modelExp_const hq0, modelExp_const_mul]
    have h3 : L - ε' ≤ modelExp q d (x n) (y n) (fun σ G => truncSurprise (ρ n) J v σ G) := by
      refine modelExp_ge_of_forall hq0 fun σ hσ => ?_
      unfold truncSurprise
      rw [edgeExp_sum]
      simp only [edgeExp_const_mul, edgeExp_profile hd]
      have := abs_lt.mp (h1 (σ v) (classSize σ) (fun r => balanced_classSize hσ r))
      linarith [this.1]
    have h4 : C * modelExp q d (x n) (y n) bad < ε' := h2
    linarith
  have hRc : (1 - δ) * n ≤ ((univ \ R).card : ℝ) := by
    have h5 : ⌊δ * (n : ℝ)⌋₊ ≤ n := by
      have : ⌊δ * (n : ℝ)⌋₊ ≤ ⌊(n : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ1)
      simpa using this
    have h6 : R.card = ⌊δ * n⌋₊ := firstVertices_card h5
    have h7 := Nat.floor_le (show 0 ≤ δ * (n : ℝ) by positivity)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), h6, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub h5]
    linarith
  have hfin : ((univ \ R).card : ℝ) * (L - 3 * ε') ≤ labelEntropy n q d (x n) (y n) := by
    refine le_trans ?_ hpt
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun v _ => hterm v
  exact final_arith hε' hε'0 hδ0 hδL (Nat.cast_nonneg _) hRc
    (labelEntropy_nonneg hxn0.le hxn.2.le hyn0.le hyn.2.le) hfin

/-- Bounded sequences: a uniform way to pass to the lower limit. -/
theorem le_liminf_of_forall_eps {f : ℕ → ℝ} {L M : ℝ} (hM : ∀ᶠ n in atTop, f n ≤ M)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, L - ε ≤ f n) : L ≤ liminf f atTop := by
  have hcob : IsCoboundedUnder (· ≥ ·) atTop f :=
    (isBoundedUnder_of_eventually_le hM).isCoboundedUnder_ge
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [← sub_le_iff_le_add]
  exact le_liminf_of_le hcob (h ε hε)

/-- Conditional label entropy per vertex. -/
noncomputable def entropyRate (d q : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  labelEntropy n q d (a / slotDegree n d) (b / slotDegree n d) / n

theorem entropyRate_bounds (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ n in atTop, 0 ≤ entropyRate d q a b n ∧ entropyRate d q a b n ≤ Real.log q := by
  filter_upwards [(sparse_prob hd a).2.1 ha, (sparse_prob hd b).2.1 hb, eventually_gt_atTop 0]
    with n hx hy hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨div_nonneg (labelEntropy_nonneg hx.1 hx.2.le hy.1 hy.2.le) hn'.le, ?_⟩
  unfold entropyRate
  rw [div_le_iff₀ hn', mul_comm]
  exact (labelEntropy_le_log_card (by omega) hx.1 hx.2.le hy.1 hy.2.le).trans
    (log_card_balanced_le (by omega) n)

/-- **Isolate-reservoir single-vertex bound.** Under exact balance the conditional entropy
of the labels per vertex is asymptotically at least the local posterior entropy. -/
theorem localEntropy_le_liminf (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    localEntropy d q a b ≤ liminf (entropyRate d q a b) atTop := by
  have ha : 0 < a := hb.trans_le hab
  have hp0 : 0 < monoFrac q d := by rw [monoFrac]; positivity
  have hnn (τ : Fin q → ℕ) : 0 ≤ (∏ r : Fin q,
      poissonWeight (monoFrac q d * if r.val = 0 then a else b) (τ r)) *
        softmaxEntropy (fun r => (τ r : ℝ) * Real.log (a / b)) := by
    refine mul_nonneg (Finset.prod_nonneg fun r _ => ?_) (Finset.sum_nonneg fun r _ => ?_)
    · unfold poissonWeight; split_ifs <;> positivity
    · have hs : 0 < ∑ j, Real.exp ((τ j : ℝ) * Real.log (a / b)) :=
        Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨r, mem_univ _⟩
      refine Real.negMulLog_nonneg (div_nonneg (Real.exp_pos _).le hs.le) ?_
      exact (div_le_one hs).mpr (Finset.single_le_sum
        (f := fun j => Real.exp ((τ j : ℝ) * Real.log (a / b)))
        (fun j _ => (Real.exp_pos _).le) (mem_univ r))
  refine Real.tsum_le_of_sum_le hnn fun u => ?_
  let J := u.sup fun τ => univ.sup τ
  have hu : u ⊆ profileBox q J := by
    intro τ hτ
    rw [mem_profileBox]
    intro r
    exact (Finset.le_sup (f := τ) (mem_univ r)).trans
      (Finset.le_sup (f := fun τ : Fin q → ℕ => univ.sup τ) hτ)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hu fun τ _ _ => hnn τ).trans ?_
  refine le_liminf_of_forall_eps
    ((entropyRate_bounds hq hd ha.le hb.le).mono fun _ h => h.2) fun ε hε => ?_
  filter_upwards [box_entropy_bound hq hd hb hab J hε, eventually_gt_atTop 0] with n h hn
  unfold entropyRate
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  exact h

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
