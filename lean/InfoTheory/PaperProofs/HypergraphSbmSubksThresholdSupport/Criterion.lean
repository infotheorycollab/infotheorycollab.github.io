import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Recovery

/-! The divergence-to-recovery criterion at the exact parameters. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q d : ℕ}

/-- The relative entropy is at most a constant times the posterior pair statistic. -/
theorem nullDivergence_le_pairStat (hq : 0 < q) {x y : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) (hy1 : y < 1) {z : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (hzdef : z = monoFrac q d * x + (1 - monoFrac q d) * y) :
    nullDivergence n q d x y z ≤ (x - y) ^ 2 * (1 / (z * (1 - z))) *
      modelExp q d x y (fun σ G => ∑ τ, (posteriorDraw n q d hq x y).law G τ * pairStat d σ τ) := by
  classical
  set p := monoFrac q d with hp
  have hΩ : (0 : ℝ) < (balancedLabelings n q).card := by
    exact_mod_cast (balancedLabelings_nonempty hq n).card_pos
  let w (σ : Fin n → Fin q) : ℝ := if Balanced σ then 1 / ((balancedLabelings n q).card : ℝ) else 0
  have hw0 (σ) : 0 ≤ w σ := by simp only [w]; split_ifs <;> positivity
  have hw1 : ∑ σ, w σ = 1 := by
    simp only [w]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change ((balancedLabelings n q).card : ℝ) * _ = 1
    field_simp
  have hwJ (G : Hypergraph n) (σ : Fin n → Fin q) :
      w σ * edgeWeight (slots n d) (edgeProb x y σ) G = jointLaw d x y G σ := by
    simp only [w, jointLaw, condLaw]; split_ifs <;> ring
  have hmix (G : Hypergraph n) :
      mixWeight w (fun σ => edgeProb x y σ) (slots n d) G = graphLaw q d x y G :=
    Finset.sum_congr rfl fun σ _ => hwJ G σ
  let f (e : Finset (Fin n)) (σ : Fin n → Fin q) : ℝ :=
    (if Monochromatic σ e then (1 : ℝ) else 0) - p
  have hdev (e : Finset (Fin n)) (G : Hypergraph n) :
      mixDev w (fun σ => edgeProb x y σ) (fun _ => z) e (slots n d) G =
        (x - y) * ∑ σ, jointLaw d x y G σ * f e σ := by
    unfold mixDev
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hwJ, hzdef]
    simp only [f, edgeProb]
    split_ifs <;> ring
  have hp01 (σ : Fin n → Fin q) (e : Finset (Fin n)) := edgeProb_mem hx.le hx1.le hy.le hy1.le σ e
  have h := mixture_kl_le hw0 hw1 (P := fun σ => edgeProb x y σ) (c := fun _ => z) (slots n d)
    (fun σ e _ => (hp01 σ e).1) (fun σ e _ => (hp01 σ e).2) (fun _ _ => hz) (fun _ _ => hz1)
  simp only [hmix, hdev] at h
  refine h.trans (le_of_eq ?_)
  rw [← Finset.sum_mul, Finset.sum_comm, modelExp_eq_sum, mul_right_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun G hG => ?_
  have hG' := Finset.mem_powerset.mp hG
  have hJ := fun σ => jointLaw_nonneg (q := q) hx.le hx1.le hy.le hy1.le hG' σ
  set g := graphLaw q d x y G with hg
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun σ _ => hJ σ
  rcases hg0.eq_or_lt with h0 | h0
  · have hz' : ∀ σ, jointLaw d x y G σ = 0 := fun σ =>
      (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => hJ σ).mp h0.symm σ (mem_univ _)
    simp [hz']
  have hlaw (τ : Fin n → Fin q) :
      (posteriorDraw n q d hq x y).law G τ = jointLaw d x y G τ / g := by
    simp only [posteriorDraw]
    rw [if_pos ⟨hJ, h0⟩]
  simp only [hlaw, pairStat]
  have hsq (e : Finset (Fin n)) : ((x - y) * ∑ σ, jointLaw d x y G σ * f e σ) ^ 2 / g =
      (x - y) ^ 2 * ∑ σ, ∑ τ, jointLaw d x y G σ * (jointLaw d x y G τ / g * (f e σ * f e τ)) := by
    rw [mul_pow, mul_div_assoc, sq (∑ σ, _), Finset.sum_mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun τ _ => by ring
  simp only [hsq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

theorem overlap_le_one (hn : 0 < n) (τ σ : Fin n → Fin q) : overlap τ σ ≤ 1 := by
  refine Finset.sup'_le _ _ fun π _ => ?_
  rw [div_le_one (by exact_mod_cast hn)]
  exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)

theorem expectedOverlap_bounds (hq : 0 < q) (hn : 0 < n) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (T : Estimator n q) :
    1 / (q : ℝ) ≤ expectedOverlap d x y T ∧ expectedOverlap d x y T ≤ 1 := by
  have havg (G : Hypergraph n) (c : ℝ) : ∑ τ, T.law G τ * c = c := by
    rw [← Finset.sum_mul, T.sum_one, one_mul]
  unfold expectedOverlap
  constructor
  · rw [← modelExp_const (n := n) (d := d) hq x y (1 / (q : ℝ))]
    refine modelExp_mono hx hx1 hy hy1 fun σ G _ _ _ => ?_
    rw [← havg G (1 / (q : ℝ))]
    exact Finset.sum_le_sum fun τ _ =>
      mul_le_mul_of_nonneg_left (overlap_ge hq hn τ σ) (T.nonneg G τ)
  · rw [← modelExp_const (n := n) (d := d) hq x y 1]
    refine modelExp_mono hx hx1 hy hy1 fun σ G _ _ _ => ?_
    rw [← havg G 1]
    exact Finset.sum_le_sum fun τ _ =>
      mul_le_mul_of_nonneg_left (overlap_le_one hn τ σ) (T.nonneg G τ)

/-- Expected overlap of the posterior draw at `(d, q, a, b)`. -/
noncomputable def posteriorOverlap (d q : ℕ) (hq : 0 < q) (a b : ℝ) (n : ℕ) : ℝ :=
  expectedOverlap d (a / slotDegree n d) (b / slotDegree n d)
    (posteriorDraw n q d hq (a / slotDegree n d) (b / slotDegree n d))

/-- A linear relative entropy forces nontrivial overlap of a posterior draw. -/
theorem posteriorOverlap_of_divergence (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {l : ℝ} (hl : 0 < l) (h : ∀ᶠ n in atTop, l ≤ divergenceRate d q a b n) :
    ∃ δ > 0, 1 / (q : ℝ) + δ ≤ liminf (posteriorOverlap d q (by omega) a b) atTop := by
  have hq0 : 0 < q := by omega
  have hc := meanDegree_pos hq0 d ha hb
  set c := meanDegree d q a b with hcdef
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set κ := 2 * (a - b) ^ 2 / (d * c) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  obtain ⟨η, hη, hstat⟩ := pairStat_le (q := q) (d := d) hq (by omega)
    (show 0 < l / (12 * (κ + 1)) by positivity)
  set ε := l / (12 * (κ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hN := slotDegree_tendsto hd
  refine ⟨3 * l * η / (4 * (κ + 1)), by positivity, ?_⟩
  have hup : ∀ᶠ n in atTop, posteriorOverlap d q hq0 a b n ≤ 1 := by
    filter_upwards [(sparse_prob hd a).2.1 ha.le, (sparse_prob hd b).2.1 hb.le,
      eventually_gt_atTop 0] with n ha1 hb1 hn
    exact (expectedOverlap_bounds hq0 hn ha1.1 ha1.2.le hb1.1 hb1.2.le _).2
  refine le_liminf_of_le (isBoundedUnder_of_eventually_le hup).isCoboundedUnder_ge ?_
  filter_upwards [h, hstat, (sparse_prob hd a).2.1 ha.le, (sparse_prob hd b).2.1 hb.le,
    (sparse_prob hd c).2.1 hc.le, (sparse_prob hd a).2.2 ha, (sparse_prob hd b).2.2 hb,
    (sparse_prob hd c).2.2 hc, eventually_ge_atTop d, hN.eventually_ge_atTop (2 * c)]
    with n h1 h2 ha1 hb1 hc1 ha2 hb2 hc2 hn hNc
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hNn : 0 < slotDegree n d := by linarith
  set N := slotDegree n d
  have hC : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hn
  set T := posteriorDraw n q d hq0 (a / N) (b / N) with hT
  obtain ⟨hov, -⟩ := expectedOverlap_bounds (d := d) hq0 hn0 ha1.1 ha1.2.le hb1.1 hb1.2.le T
  set O := expectedOverlap d (a / N) (b / N) T with hO
  have hdiv := nullDivergence_le_pairStat (n := n) (d := d) hq0 ha2 ha1.2 hb2 hb1.2 hc2 hc1.2
    (by rw [hcdef, meanDegree]; ring)
  have hE : modelExp q d (a / N) (b / N) (fun σ G => ∑ τ, T.law G τ * pairStat d σ τ) ≤
      n.choose d * (3 * ε + (O - 1 / q) / η) := by
    have hlin : (n.choose d : ℝ) * (3 * ε + (O - 1 / q) / η) =
        modelExp q d (a / N) (b / N) (fun σ G => (n.choose d * (3 * ε - 1 / q / η) : ℝ) +
          (n.choose d / η : ℝ) * ∑ τ, T.law G τ * overlap τ σ) := by
      rw [modelExp_add (F := fun _ _ => (n.choose d * (3 * ε - 1 / q / η) : ℝ))
        (F' := fun σ G => (n.choose d / η : ℝ) * ∑ τ, T.law G τ * overlap τ σ),
        modelExp_const hq0, modelExp_const_mul]
      change _ = _ + _ * O
      ring
    rw [hlin]
    refine modelExp_mono ha1.1 ha1.2.le hb1.1 hb1.2.le fun σ G hG hσ hpos => ?_
    have hJ := fun σ => jointLaw_nonneg (q := q) ha1.1 ha1.2.le hb1.1 hb1.2.le hG σ
    have hg : 0 < graphLaw q d (a / N) (b / N) G :=
      hpos.trans_le (Finset.single_le_sum (fun σ _ => hJ σ) (mem_univ σ))
    have hle : ∀ τ, T.law G τ * pairStat d σ τ ≤
        T.law G τ * (n.choose d * (3 * ε + (overlap τ σ - 1 / q) / η)) := by
      intro τ
      by_cases hτ : Balanced τ
      · exact mul_le_mul_of_nonneg_left (h2 σ τ hσ hτ) (T.nonneg G τ)
      · have : T.law G τ = 0 := by
          simp only [hT, posteriorDraw]
          rw [if_pos ⟨hJ, hg⟩]; simp [jointLaw, hτ]
        rw [this]; simp
    refine (Finset.sum_le_sum fun τ _ => hle τ).trans (le_of_eq ?_)
    have h3 : ∀ τ, T.law G τ * (n.choose d * (3 * ε + (overlap τ σ - 1 / q) / η)) =
        T.law G τ * (n.choose d * (3 * ε - 1 / q / η)) +
          n.choose d / η * (T.law G τ * overlap τ σ) := fun τ => by ring
    rw [Finset.sum_congr rfl fun τ _ => h3 τ, Finset.sum_add_distrib, ← Finset.sum_mul, T.sum_one,
      one_mul, ← Finset.mul_sum]
  have hO0 : 0 ≤ (O - 1 / q) / η := div_nonneg (by linarith) hη.le
  have hbound : divergenceRate d q a b n ≤ κ * (3 * ε + (O - 1 / q) / η) := by
    unfold divergenceRate
    rw [← hcdef, div_le_iff₀ hn']
    have hcN : c / N ≤ 1 / 2 := by rw [div_le_iff₀ hNn]; linarith
    have hpre : (a / N - b / N) ^ 2 * (1 / (c / N * (1 - c / N))) * n.choose d ≤ κ * n := by
      have hs := slotDegree_mul (d := d) (by omega) (show 1 ≤ n by omega)
      have hs' : (n.choose d : ℝ) = n * N / d := by rw [← hs]; field_simp
      have h4 : 1 / (1 - c / N) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have h5 : (a / N - b / N) ^ 2 * (1 / (c / N * (1 - c / N))) * n.choose d =
          (a - b) ^ 2 / (d * c) * n * (1 / (1 - c / N)) := by
        rw [hs']
        have : (1 - c / N) ≠ 0 := by linarith
        generalize hu : 1 - c / N = u at *
        field_simp
      rw [h5, hκ]
      calc _ ≤ (a - b) ^ 2 / (d * c) * n * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have hpos : 0 ≤ (a / N - b / N) ^ 2 * (1 / (c / N * (1 - c / N))) := by
      have : 0 ≤ 1 - c / N := by linarith
      positivity
    calc _ ≤ _ := hdiv
      _ ≤ (a / N - b / N) ^ 2 * (1 / (c / N * (1 - c / N))) *
          (n.choose d * (3 * ε + (O - 1 / q) / η)) := mul_le_mul_of_nonneg_left hE hpos
      _ = (a / N - b / N) ^ 2 * (1 / (c / N * (1 - c / N))) * n.choose d *
          (3 * ε + (O - 1 / q) / η) := by ring
      _ ≤ κ * n * (3 * ε + (O - 1 / q) / η) := mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = _ := by ring
  change _ ≤ O
  have h6 : l ≤ (κ + 1) * (3 * ε + (O - 1 / q) / η) := by
    refine (h1.trans hbound).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h7 : (κ + 1) * (3 * ε) = l / 4 := by rw [hε]; field_simp; ring
  have h8 : 3 * l / 4 ≤ (κ + 1) * ((O - 1 / q) / η) := by linarith
  have h9 : 3 * l * η / (4 * (κ + 1)) ≤ O - 1 / q := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h8 hη.le
    have e1 : (κ + 1) * ((O - 1 / q) / η) * η = (κ + 1) * (O - 1 / q) := by field_simp
    rw [e1] at this
    linarith
  linarith

theorem divergenceRate_bounded_below (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : ∀ᶠ n in atTop,
      likelihoodRate d q a b - Real.log q - 1 ≤ divergenceRate d q a b n := by
  filter_upwards [(divergence_decomposition hq hd ha hb).eventually_const_lt
    (show likelihoodRate d q a b - Real.log q - 1 < _ by linarith),
    entropyRate_bounds hq hd ha.le hb.le] with n h1 h2
  linarith [h2.1]

/-- The two forms of the criterion are equivalent. -/
theorem divergence_pos_iff (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < liminf (divergenceRate d q a b) atTop ↔
      Real.log q < likelihoodRate d q a b + liminf (entropyRate d q a b) atTop := by
  have hdec := divergence_decomposition hq hd ha hb
  have hb1 := entropyRate_bounds hq hd ha.le hb.le (q := q) (d := d)
  have hEb : IsBoundedUnder (· ≥ ·) atTop (entropyRate d q a b) :=
    isBoundedUnder_of_eventually_ge (hb1.mono fun _ h => h.1)
  have hEc : IsCoboundedUnder (· ≥ ·) atTop (entropyRate d q a b) :=
    (isBoundedUnder_of_eventually_le (hb1.mono fun _ h => h.2)).isCoboundedUnder_ge
  have hDb : IsBoundedUnder (· ≥ ·) atTop (divergenceRate d q a b) :=
    isBoundedUnder_of_eventually_ge (divergenceRate_bounded_below hq hd ha hb)
  have hDu : ∀ᶠ n in atTop, divergenceRate d q a b n ≤ likelihoodRate d q a b + 1 := by
    filter_upwards [hdec.eventually_lt_const
      (show likelihoodRate d q a b - Real.log q < likelihoodRate d q a b - Real.log q + 1 by
        linarith), hb1] with n h1 h2
    linarith [h2.2]
  have hDc : IsCoboundedUnder (· ≥ ·) atTop (divergenceRate d q a b) :=
    (isBoundedUnder_of_eventually_le hDu).isCoboundedUnder_ge
  constructor
  · intro h
    obtain ⟨l, hl0, hl⟩ := exists_between h
    have h1 : l / 2 + Real.log q - likelihoodRate d q a b ≤ liminf (entropyRate d q a b) atTop := by
      refine le_liminf_of_le hEc ?_
      filter_upwards [eventually_lt_of_lt_liminf hl hDb, hdec.eventually_lt_const
        (show likelihoodRate d q a b - Real.log q < likelihoodRate d q a b - Real.log q + l / 2 by
          linarith)] with n h1 h2
      linarith
    linarith
  · intro h
    set E := liminf (entropyRate d q a b) atTop
    set l := likelihoodRate d q a b + E - Real.log q with hl
    have hl0 : 0 < l := by linarith
    refine lt_of_lt_of_le (show 0 < l / 2 by positivity) (le_liminf_of_le hDc ?_)
    filter_upwards [eventually_lt_of_lt_liminf (show E - l / 4 < E by linarith) hEb,
      hdec.eventually_const_lt
        (show likelihoodRate d q a b - Real.log q - l / 4 < likelihoodRate d q a b - Real.log q by
          linarith)] with n h1 h2
    linarith

/-- **Divergence-to-recovery criterion** at the exact parameters, through a posterior draw. -/
theorem posterior_recovery_of_divergence (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (h : 0 < liminf (divergenceRate d q a b) atTop) :
    1 / (q : ℝ) < liminf (posteriorOverlap d q (by omega) a b) atTop := by
  obtain ⟨l, hl0, hl⟩ := exists_between h
  have hDb : IsBoundedUnder (· ≥ ·) atTop (divergenceRate d q a b) :=
    isBoundedUnder_of_eventually_ge (divergenceRate_bounded_below hq hd ha hb)
  obtain ⟨δ, hδ, h1⟩ := posteriorOverlap_of_divergence hq hd ha hb hl0
    ((eventually_lt_of_lt_liminf hl hDb).mono fun _ h => h.le)
  linarith

theorem weakRecovery_of_divergence (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (h : 0 < liminf (divergenceRate d q a b) atTop) : WeakRecovery d q a b := by
  have h1 := posterior_recovery_of_divergence hq hd ha hb h
  exact ⟨_, sub_pos.mpr h1, fun n => posteriorDraw n q d (by omega) _ _,
    (by change 1 / (q : ℝ) + (liminf (posteriorOverlap d q (by omega) a b) atTop - 1 / q) ≤
          liminf (posteriorOverlap d q (by omega) a b) atTop; linarith)⟩

/-- Weak recovery from a lower bound on the conditional entropy. -/
theorem weakRecovery_of_entropy (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log q < likelihoodRate d q a b + liminf (entropyRate d q a b) atTop) :
    WeakRecovery d q a b :=
  weakRecovery_of_divergence hq hd ha hb ((divergence_pos_iff hq hd ha hb).mpr h)

/-- Reservoir form of the recovery criterion. -/
theorem weakRecovery_of_localEntropy (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (hb : 0 < b)
    (hab : b ≤ a) (h : Real.log q < likelihoodRate d q a b + localEntropy d q a b) :
    WeakRecovery d q a b :=
  weakRecovery_of_entropy hq hd (hb.trans_le hab) hb
    (h.trans_le (add_le_add le_rfl (localEntropy_le_liminf hq hd hb hab)))

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
