import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.CitedInputs

/-! Component sizes of the signal hypergraph and the limit of `n⁻¹ H(σ | H)`. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q d : ℕ}

/-- Number of vertices in components of size `j`. -/
noncomputable def compCount (G : Hypergraph n) (j : ℕ) : ℝ :=
  ((univ.filter fun v => (component G v).card = j).card : ℝ)

/-- Vertices with label `r`. -/
def colorClass (σ : Fin n → Fin q) (r : Fin q) : Finset (Fin n) := univ.filter fun v => σ v = r

theorem mem_colorClass {σ : Fin n → Fin q} {r : Fin q} {v : Fin n} :
    v ∈ colorClass σ r ↔ σ v = r := by simp [colorClass]

theorem edgeExp_congr_support {α : Type*} [DecidableEq α] {E : Finset α} {p : α → ℝ}
    {F F' : Finset α → ℝ} (h : ∀ G ⊆ E, (∀ e ∈ G, p e ≠ 0) → F G = F' G) :
    edgeExp E p F = edgeExp E p F' := by
  refine Finset.sum_congr rfl fun G hG => ?_
  by_cases h0 : ∀ e ∈ G, p e ≠ 0
  · rw [h G (Finset.mem_powerset.mp hG) h0]
  · push Not at h0
    obtain ⟨e, he, hz⟩ := h0
    rw [edgeWeight, Finset.prod_eq_zero he hz]; simp

/-- Inside a class, components only see the hyperedges of that class. -/
theorem component_class {G : Hypergraph n} (hG : G ⊆ slots n d) {σ : Fin n → Fin q}
    (hm : ∀ e ∈ G, Monochromatic σ e) {r : Fin q} {v : Fin n} (hv : σ v = r) :
    component G v = component (G ∩ powersetCard d (colorClass σ r)) v := by
  have hstep {u w : Fin n} (hu : σ u = r) (h : Adjacent G u w) :
      Adjacent (G ∩ powersetCard d (colorClass σ r)) u w := by
    obtain ⟨e, he, hue, hwe⟩ := h
    refine ⟨e, Finset.mem_inter.mpr ⟨he, Finset.mem_powersetCard.mpr
      ⟨fun z hz => ?_, (Finset.mem_powersetCard.mp (hG he)).2⟩⟩, hue, hwe⟩
    simp only [colorClass, Finset.mem_filter, mem_univ, true_and]
    rw [hm e he z hz u hue, hu]
  ext w
  constructor
  · intro hw
    rw [mem_component] at hw ⊢
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
      refine ih.tail (hstep ?_ hbc)
      rw [component_const hm (mem_component.mpr hab), hv]
  · intro hw
    rw [mem_component] at hw ⊢
    refine Relation.ReflTransGen.mono (p := Adjacent G) (fun u z h => ?_) _ _ hw
    obtain ⟨e, he, h1, h2⟩ := h
    exact ⟨e, (Finset.mem_inter.mp he).1, h1, h2⟩

/-- Given the labels, component counts split over the classes. -/
theorem edgeExp_compCount (hd : 1 ≤ d) (x : ℝ) (σ : Fin n → Fin q) (j : ℕ) :
    edgeExp (slots n d) (edgeProb x 0 σ) (fun G => compCount G j) =
      ∑ r, (classSize σ r : ℝ) * componentProfile d (colorClass σ r) x j := by
  let g (r : Fin q) (H : Hypergraph n) : ℝ :=
    (((colorClass σ r).filter fun v => (component H v).card = j).card : ℝ)
  have h1 : edgeExp (slots n d) (edgeProb x 0 σ) (fun G => compCount G j) =
      edgeExp (slots n d) (edgeProb x 0 σ)
        (fun G => ∑ r, g r (G ∩ powersetCard d (colorClass σ r))) := by
    refine edgeExp_congr_support fun G hG hne => ?_
    have hm : ∀ e ∈ G, Monochromatic σ e := by
      intro e he
      by_contra h
      exact hne e he (by rw [edgeProb, if_neg h])
    unfold compCount
    rw [Finset.card_eq_sum_card_fiberwise (f := σ) (t := univ) (fun _ _ => by simp)]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [g]
    refine congrArg (fun s : Finset (Fin n) => (s.card : ℝ)) (Finset.ext fun v => ?_)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_colorClass]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, by rw [← component_class hG hm h3]; exact h2⟩
    · rintro ⟨h2, h3⟩; exact ⟨⟨mem_univ _, by rw [component_class hG hm h2]; exact h3⟩, h2⟩
  rw [h1, edgeExp_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [edgeExp_inter _ (powersetCard d (colorClass σ r)) (g r)]
  have h2 : slots n d ∩ powersetCard d (colorClass σ r) = powersetCard d (colorClass σ r) :=
    Finset.inter_eq_right.mpr (Finset.powersetCard_mono (Finset.subset_univ _))
  rw [h2]
  have h3 : edgeExp (powersetCard d (colorClass σ r)) (edgeProb x 0 σ) (g r) =
      edgeExp (powersetCard d (colorClass σ r)) (fun _ => x) (g r) := by
    refine edgeExp_congr (fun e he => ?_) fun _ _ => rfl
    rw [edgeProb, if_pos]
    intro u hu w hw
    have hs := (Finset.mem_powersetCard.mp he).1
    have h4 := hs hu; have h5 := hs hw
    simp only [colorClass, Finset.mem_filter, mem_univ, true_and] at h4 h5
    rw [h4, h5]
  rw [h3]
  unfold componentProfile
  change _ = ((colorClass σ r).card : ℝ) * _
  by_cases h0 : ((colorClass σ r).card : ℝ) = 0
  · have h0' : colorClass σ r = ∅ := by
      rw [← Finset.card_eq_zero]; exact_mod_cast h0
    rw [h0, zero_mul]
    simp only [g, h0', Finset.filter_empty, Finset.card_empty, Nat.cast_zero, edgeExp_const]
  · field_simp
    rfl

/-- Limits along every admissible sequence are uniform. -/
theorem uniform_of_seq {S : ℕ → Type*} (good : ∀ n, S n → Prop) (hne : ∀ n, ∃ s, good n s)
    {f : ∀ n, S n → ℝ} {L : ℝ}
    (h : ∀ s : ∀ n, S n, (∀ n, good n (s n)) → Tendsto (fun n => f n (s n)) atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ s, good n s → |f n s - L| < ε := by
  classical
  let s : ∀ n, S n := fun n =>
    if hb : ∃ s, good n s ∧ ¬ |f n s - L| < ε then hb.choose else (hne n).choose
  have hs : ∀ n, good n (s n) := by
    intro n
    by_cases hb : ∃ s, good n s ∧ ¬ |f n s - L| < ε
    · simp only [s, dif_pos hb]; exact hb.choose_spec.1
    · simp only [s, dif_neg hb]; exact (hne n).choose_spec
  filter_upwards [(Metric.tendsto_nhds.mp (h s hs)) ε hε] with n hn t ht
  by_contra hc
  have hb : ∃ s, good n s ∧ ¬ |f n s - L| < ε := ⟨t, ht, hc⟩
  simp only [s, dif_pos hb, Real.dist_eq] at hn
  exact hb.choose_spec.2 hn

/-- Limit of the component counts of the signal hypergraph. -/
theorem compCount_limit (hC : PoissonHypertreeLimit d) (hq : 0 < q) (hd : 2 ≤ d) {x : ℕ → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hx : Tendsto (fun n => slotDegree n d * x n) atTop (𝓝 α))
    (hx0 : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n < 1) :
    ∃ t, IsTotalProgeny (d - 1) (monoFrac q d * α) t ∧ ∀ j,
      Tendsto (fun n : ℕ => modelExp q d (x n) 0 (fun (_ : Fin n → Fin q) G => compCount G j) / n)
        atTop (𝓝 (t j)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨t, ht, hlim⟩ := hC (monoFrac q d * α) (mul_nonneg (monoFrac_mem hq d).1.le hα)
  refine ⟨t, ht, fun j => ?_⟩
  have hN := slotDegree_tendsto hd
  -- one class
  have hclass : ∀ S : ∀ n : ℕ, Finset (Fin n), (∀ n, |(q : ℝ) * (S n).card - n| ≤ q) →
      Tendsto (fun n => ((S n).card : ℝ) / n * componentProfile d (S n) (x n) j) atTop
        (𝓝 (1 / q * t j)) := by
    intro S hS
    have hb : NearBalanced q (fun n => (S n).card) := hS
    have h1 := hb.div_tendsto hq
    refine h1.mul (hlim S x (tendsto_atTop_of_div (by positivity) h1) ?_
      (hx0.mono fun _ h => ⟨h.1, h.2.le⟩) j)
    have h2 := (class_choose_ratio (d := d) hq hb 1).mul hx
    rw [← monoFrac_eq] at h2
    refine h2.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    field_simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hun := uniform_of_seq (S := fun n => Finset (Fin n))
    (fun n S => |(q : ℝ) * S.card - n| ≤ q) (fun n => by
      obtain ⟨σ, hσ⟩ := balancedLabelings_nonempty hq n
      exact ⟨colorClass σ ⟨0, hq⟩, balanced_classSize (by simpa [balancedLabelings] using hσ) _⟩)
    (f := fun n S => (S.card : ℝ) / n * componentProfile d S (x n) j) hclass
    (show 0 < ε / (2 * q) by positivity)
  filter_upwards [hun, eventually_gt_atTop 0] with n h1 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ : ∀ σ : Fin n → Fin q, Balanced σ →
      |edgeExp (slots n d) (edgeProb (x n) 0 σ) (fun G => compCount G j) / n - t j| ≤ ε / 2 := by
    intro σ hσ
    have e1 : t j = ∑ _r : Fin q, 1 / (q : ℝ) * t j := by simp; field_simp
    rw [edgeExp_compCount (by omega), Finset.sum_div]
    conv_lhs => rw [e1]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _r : Fin q, ε / (2 * q) := Finset.sum_le_sum fun r _ => by
          have := (h1 (colorClass σ r) (balanced_classSize hσ r)).le
          rw [mul_div_right_comm]
          exact this
      _ = _ := by simp; field_simp
  have hΩ : (0 : ℝ) < (balancedLabelings n q).card := by
    exact_mod_cast (balancedLabelings_nonempty hq n).card_pos
  have e2 : modelExp q d (x n) 0 (fun (_ : Fin n → Fin q) G => compCount G j) / n - t j =
      (∑ σ ∈ balancedLabelings n q,
        (edgeExp (slots n d) (edgeProb (x n) 0 σ) (fun G => compCount G j) / n - t j)) /
          (balancedLabelings n q).card := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
    unfold modelExp
    field_simp
  rw [Real.dist_eq, e2, abs_div, abs_of_pos hΩ, div_lt_iff₀ hΩ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc _ ≤ ∑ _σ ∈ balancedLabelings n q, ε / 2 :=
        Finset.sum_le_sum fun σ h => hσ σ (by simpa [balancedLabelings] using h)
    _ = ε / 2 * (balancedLabelings n q).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ < _ := by nlinarith

theorem sum_invSize_small (G : Hypergraph n) (J : ℕ) :
    ∑ v with (component G v).card ≤ J, invSize G v =
      ∑ j ∈ Finset.range (J + 1), 1 / (j : ℝ) * compCount G j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => (component G v).card)
    (t := Finset.range (J + 1)) (fun v hv => by
      simp only [Finset.mem_filter] at hv
      exact Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ J := by have := Finset.mem_range.mp hj; omega
  have h1 : ((univ.filter fun v => (component G v).card ≤ J).filter
      fun v => (component G v).card = j) = univ.filter fun v => (component G v).card = j := by
    ext v; simp only [Finset.mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hj', h⟩⟩
  rw [h1, Finset.sum_congr rfl fun v hv => by
    rw [invSize, (Finset.mem_filter.mp hv).2], Finset.sum_const, nsmul_eq_mul, compCount]
  ring

theorem sum_invSize_le (G : Hypergraph n) (J : ℕ) :
    ∑ v, invSize G v ≤ ∑ j ∈ Finset.range (J + 1), 1 / (j : ℝ) * compCount G j + n / (J + 1) := by
  rw [← sum_invSize_small, ← Finset.sum_filter_add_sum_filter_not univ
    (fun v => (component G v).card ≤ J)]
  refine add_le_add le_rfl ?_
  calc _ ≤ ∑ v with ¬ (component G v).card ≤ J, 1 / ((J : ℝ) + 1) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have h := (Finset.mem_filter.mp hv).2
        unfold invSize
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (by omega : J + 1 ≤ (component G v).card)
    _ ≤ ∑ _v : Fin n, 1 / ((J : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ = _ := by simp; ring

/-- **Branching-progeny entropy.** `n⁻¹ H(σ | H) → κ(s, d) log q` for the signal hypergraph,
given the cited local limit. -/
theorem signalEntropy_tendsto (hC : PoissonHypertreeLimit d) (hq : 2 ≤ q) (hd : 2 ≤ d)
    {x : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hx : Tendsto (fun n => slotDegree n d * x n) atTop (𝓝 α))
    (hx0 : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n < 1) :
    Tendsto (fun n : ℕ => labelEntropy n q d (x n) 0 / n) atTop
      (𝓝 (componentFactor d (monoFrac q d * α) * Real.log q)) := by
  classical
  have hq0 : 0 < q := by omega
  have hp := (monoFrac_mem hq0 d).1
  have hN := slotDegree_tendsto hd
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  obtain ⟨t, ht, hcnt⟩ := compCount_limit hC hq0 hd hα.le hx hx0
  have hκ := ht.tsum_div_eq_componentFactor (d := d) (by omega) (by positivity)
  set κ := componentFactor d (monoFrac q d * α)
  have hxpos : ∀ᶠ n in atTop, 0 < x n := by
    filter_upwards [hx.eventually_const_lt hα, hN.eventually_gt_atTop 0] with n h1 h2
    exact (mul_pos_iff_of_pos_left h2).mp h1
  -- truncated progeny sums
  have hsum : Tendsto (fun J => ∑ j ∈ Finset.range (J + 1), t j / j) atTop (𝓝 κ) := by
    rw [← hκ]
    exact ht.summable_div.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hE (J : ℕ) : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range (J + 1), 1 / (j : ℝ) *
      modelExp q d (x n) 0 (fun (_ : Fin n → Fin q) G => compCount G j)) / n) atTop
      (𝓝 (∑ j ∈ Finset.range (J + 1), t j / j)) := by
    have := tendsto_finsetSum (Finset.range (J + 1)) fun j _ => (hcnt j).const_mul (1 / (j : ℝ))
    simp only [one_div_mul_eq_div] at this
    refine this.congr fun n => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hEe (J n : ℕ) : modelExp q d (x n) 0 (fun (_ : Fin n → Fin q) G =>
      ∑ j ∈ Finset.range (J + 1), 1 / (j : ℝ) * compCount G j) =
      ∑ j ∈ Finset.range (J + 1), 1 / (j : ℝ) *
        modelExp q d (x n) 0 (fun (_ : Fin n → Fin q) G => compCount G j) := by
    rw [modelExp_sum]
    exact Finset.sum_congr rfl fun j _ => modelExp_const_mul _ _ _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set e := ε / (8 * (Real.log q + 1)) with he
  have he0 : 0 < e := by positivity
  have heq : e * Real.log q ≤ ε / 8 := by
    rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨J, hJ1, hJ2⟩ := ((Metric.tendsto_nhds.mp hsum e he0).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he0)).exists
  rw [Real.dist_eq] at hJ1
  set δ := min 1 e with hδ
  have hδ0 : 0 < δ := lt_min one_pos he0
  set c := Real.exp (-(ε / 8)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := by rw [hc, Real.exp_lt_one_iff]; linarith
  have hbad := reservoir_bad_tendsto (q := q) hq hd hα.le le_rfl hx
    (by simp : Tendsto (fun n => slotDegree n d * (0 : ℝ)) atTop (𝓝 0)) hx0
    (Eventually.of_forall fun _ => ⟨le_rfl, zero_lt_one⟩) hδ0 (min_le_left _ _) hc0.le hc1 J
  filter_upwards [Metric.tendsto_nhds.mp (hE J) e he0, hbad.eventually_lt_const he0, hx0, hxpos,
    eventually_gt_atTop 0] with n h1 h2 hxn hxn0 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set A := ∑ j ∈ Finset.range (J + 1), 1 / (j : ℝ) *
    modelExp q d (x n) 0 (fun (_ : Fin n → Fin q) G => compCount G j) with hA
  rw [Real.dist_eq] at h1
  set R := firstVertices n ⌊δ * n⌋₊
  have hRn : (R.card : ℝ) ≤ δ * n := by
    have h5 : ⌊δ * (n : ℝ)⌋₊ ≤ n := by
      have : ⌊δ * (n : ℝ)⌋₊ ≤ ⌊(n : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_left _ _))
      simpa using this
    rw [firstVertices_card h5]
    exact Nat.floor_le (by positivity)
  have hup : labelEntropy n q d (x n) 0 ≤ Real.log q * (A + n * e) := by
    refine (component_entropy_le hq0 hxn.1 hxn.2.le).trans ?_
    rw [modelExp_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hlogq.le
    refine (modelExp_mono hxn.1 hxn.2.le le_rfl zero_le_one fun σ G _ _ _ =>
      sum_invSize_le G J).trans ?_
    rw [modelExp_add (F := fun _ G => ∑ j ∈ Finset.range (J + 1), 1 / (j : ℝ) * compCount G j)
      (F' := fun _ _ => (n : ℝ) / (J + 1)), modelExp_const hq0, hEe]
    refine add_le_add le_rfl ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hJ2.le hn'.le
  have hlow : n * (-(ε / 8)) + Real.log q * (A - δ * n) - n * Real.log q * e ≤
      labelEntropy n q d (x n) 0 := by
    refine le_trans ?_ (component_entropy_ge hq0 (by omega) hxn0 hxn.2 R hc0 hc1.le J)
    have e3 : modelExp q d (x n) 0 (fun (σ : Fin n → Fin q) G => (n : ℝ) * Real.log c +
        Real.log q * ((∑ v with (component G v).card ≤ J, invSize G v) - R.card) -
          n * Real.log q * if ReservoirGood R c J σ G then 0 else 1) =
        (n * Real.log c - Real.log q * R.card) + (Real.log q * A + (-(n * Real.log q)) *
          modelExp q d (x n) 0 (fun (σ : Fin n → Fin q) G =>
            if ReservoirGood R c J σ G then 0 else 1)) := by
      rw [hA, ← hEe, ← modelExp_const_mul, ← modelExp_const_mul,
        ← modelExp_const (n := n) (d := d) hq0 (x n) 0 (n * Real.log c - Real.log q * R.card),
        ← modelExp_add, ← modelExp_add]
      congr 1
      funext σ G
      rw [sum_invSize_small]
      ring
    rw [e3, hc, Real.log_exp]
    have h6 := mul_le_mul_of_nonneg_left hRn hlogq.le
    have h7 := mul_le_mul_of_nonneg_left h2.le (mul_nonneg hn'.le hlogq.le)
    linarith
  have hAn : A = A / n * n := by field_simp
  have hδe : δ ≤ e := min_le_right _ _
  have h8 := abs_lt.mp h1
  have h9 := abs_lt.mp hJ1
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn']
    refine lt_of_lt_of_le ?_ hlow
    rw [hAn]
    have h10 : κ - 2 * e < A / n := by linarith
    have h11 := mul_lt_mul_of_pos_left h10 hlogq
    have h12 := mul_le_mul_of_nonneg_left hδe hlogq.le
    have h13 : -ε + κ * Real.log q < -(ε / 8) + Real.log q * (A / n - δ) - Real.log q * e := by
      linarith
    have := mul_lt_mul_of_pos_right h13 hn'
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn']
    refine lt_of_le_of_lt hup ?_
    rw [hAn]
    have h10 : A / n < κ + 2 * e := by linarith
    have h11 := mul_lt_mul_of_pos_left h10 hlogq
    have h13 : Real.log q * (A / n + e) < ε + κ * Real.log q := by linarith
    have := mul_lt_mul_of_pos_right h13 hn'
    linarith

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
