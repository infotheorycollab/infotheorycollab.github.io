import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.HubVariance
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.HubCount

/-! Finite moment bounds for the hub statistic at the triangular size `v = w(w+1)/2`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset Real

/-- At `2v = w(w+1)`, `m(v) = v(w-1)`. -/
theorem hub_m_tri {v w : ℕ} (hw : 1 ≤ w) (hv : 2 * v = w * (w + 1)) :
    (hubEdgeCount v w : ℝ) = v * ((w:ℝ) - 1) := by
  have hwv : w ≤ v := by nlinarith
  rw [hub_count_ge_width hwv]
  have : (2:ℝ) * v = w * (w + 1) := by exact_mod_cast hv
  linear_combination (1/2:ℝ) * this

/-- At `2v = w(w+1)`, `m(t) ≤ t(w-1)` for every `t ≤ v`. -/
theorem hub_m_le {t v w : ℕ} (hw : 1 ≤ w) (hv : 2 * v = w * (w + 1)) (ht : t ≤ v) :
    (hubEdgeCount t w : ℝ) ≤ t * ((w:ℝ) - 1) := by
  rcases le_or_gt w t with hwt | htw
  · rw [hub_count_ge_width hwt]
    have h1 : (t:ℝ) ≤ v := by exact_mod_cast ht
    have : (2:ℝ) * v = w * (w + 1) := by exact_mod_cast hv
    nlinarith
  · have h0 : t - w = 0 := by omega
    have hm : hubEdgeCount t w = t.choose 2 := by simp [hubEdgeCount, h0]
    rw [hm, real_choose_two]
    have h1 : (t:ℝ) + 1 ≤ w := by exact_mod_cast htw
    have h2 : (0:ℝ) ≤ t := by positivity
    nlinarith [mul_nonneg h2 (show (0:ℝ) ≤ 2 * w - 1 - t by linarith)]

theorem hub_m_le_nat {t v w : ℕ} (hw : 1 ≤ w) (hv : 2 * v = w * (w + 1)) (ht : t ≤ v) :
    hubEdgeCount t w ≤ t * (w - 1) := by
  have h := hub_m_le hw hv ht
  have : ((t * (w - 1) : ℕ) : ℝ) = t * ((w:ℝ) - 1) := by push_cast [Nat.cast_sub hw]; ring
  exact_mod_cast (h.trans this.ge)

/-- The combinatorial core of the residual-collision estimate. -/
theorem hub_term_nat {t v w : ℕ} (hw : 1 ≤ w) (hv : 2 * v = w * (w + 1)) (ht : t ≤ v) :
    v.choose t * v.descFactorial (v - t) * 2 ^ hubEdgeCount t w ≤
      v ^ (2 * (v - t)) * 2 ^ (t * (w - 1)) := by
  have h1 : v.choose t ≤ v ^ (v - t) := by
    rw [← Nat.choose_symm ht]; exact Nat.choose_le_pow _ _
  have h2 : v.descFactorial (v - t) ≤ v ^ (v - t) := Nat.descFactorial_le_pow _ _
  have h3 : 2 ^ hubEdgeCount t w ≤ 2 ^ (t * (w - 1)) :=
    Nat.pow_le_pow_right (by norm_num) (hub_m_le_nat hw hv ht)
  calc _ ≤ v ^ (v - t) * v ^ (v - t) * 2 ^ (t * (w - 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = _ := by rw [← pow_add, two_mul]


/-- `1 ≤ x y^v / v!` for `x = v²/y` and `v ≤ y`. -/
theorem one_le_xy {v : ℕ} {y : ℝ} (hv : 1 ≤ v) (hvy : (v:ℝ) ≤ y) :
    1 ≤ (v:ℝ) ^ 2 / y * y ^ v / v.factorial := by
  have hv1 : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hy : 0 < y := lt_of_lt_of_le (by linarith) hvy
  have hfac : (0:ℝ) < v.factorial := by exact_mod_cast Nat.factorial_pos v
  have hsplit : y ^ v = y * y ^ (v - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : (v.factorial : ℝ) ≤ (v:ℝ) ^ v := by exact_mod_cast Nat.factorial_le_pow v
  have h2 : (v:ℝ) ^ v = v * (v:ℝ) ^ (v - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : (v:ℝ) ^ (v - 1) ≤ y ^ (v - 1) := pow_le_pow_left₀ (by positivity) hvy _
  have h4 : (v:ℝ) ≤ (v:ℝ) ^ 2 := by nlinarith
  have he : (v:ℝ) ^ 2 / y * y ^ v = (v:ℝ) ^ 2 * y ^ (v - 1) := by
    rw [hsplit]; field_simp
  rw [he, le_div_iff₀ hfac, one_mul]
  calc (v.factorial : ℝ) ≤ v * (v:ℝ) ^ (v - 1) := h1.trans h2.le
    _ ≤ (v:ℝ) ^ 2 * y ^ (v - 1) := mul_le_mul h4 h3 (by positivity) (by positivity)

/-- `y^v (v²/y)^{v-t} = p^t 2^{t(w-1)} v^{2(v-t)}` for `y = p 2^{w-1}`. -/
theorem hub_yx_eq {v w t : ℕ} (ht : t ≤ v) {p : ℝ} (hp : 0 < p) :
    (p * 2 ^ (w - 1)) ^ v * ((v:ℝ) ^ 2 / (p * 2 ^ (w - 1))) ^ (v - t) =
      p ^ t * 2 ^ (t * (w - 1)) * (v:ℝ) ^ (2 * (v - t)) := by
  set y := p * 2 ^ (w - 1) with hy
  have hy0 : 0 < y := by positivity
  have hsplit : y ^ v = y ^ t * y ^ (v - t) := by rw [← pow_add]; congr 1; omega
  have hyt : y ^ t = p ^ t * 2 ^ (t * (w - 1)) := by rw [hy, mul_pow, ← pow_mul, mul_comm (w - 1)]
  rw [hsplit, div_pow, ← pow_mul, hyt]
  field_simp

/-- One term of the planted-variance sum is at most `(y^v/v!) x^{v-t}`. -/
theorem hub_term_real {v w t : ℕ} (hw : 1 ≤ w) (hv : 2 * v = w * (w + 1)) (ht : t ≤ v)
    {p q : ℝ} (hp : 0 < p) (hq : q ≤ p ^ t / t.factorial) :
    (v.choose t : ℝ) * 2 ^ hubEdgeCount t w * q ≤
      (p * 2 ^ (w - 1)) ^ v / v.factorial *
        ((v:ℝ) ^ 2 / (p * 2 ^ (w - 1))) ^ (v - t) := by
  have htf : (0:ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have hvf : (0:ℝ) < v.factorial := by exact_mod_cast Nat.factorial_pos v
  have hD : (0:ℝ) < v.descFactorial (v - t) := by
    exact_mod_cast Nat.descFactorial_pos.2 (Nat.sub_le v t)
  have hfd : (t.factorial : ℝ) * v.descFactorial (v - t) = v.factorial := by
    have := Nat.factorial_mul_descFactorial (n := v) (k := v - t) (Nat.sub_le v t)
    rw [show v - (v - t) = t by omega] at this
    exact_mod_cast this
  have hnatR : (v.choose t : ℝ) * v.descFactorial (v - t) * 2 ^ hubEdgeCount t w ≤
      (v:ℝ) ^ (2 * (v - t)) * 2 ^ (t * (w - 1)) := by exact_mod_cast hub_term_nat hw hv ht
  calc (v.choose t : ℝ) * 2 ^ hubEdgeCount t w * q
      ≤ (v.choose t : ℝ) * 2 ^ hubEdgeCount t w * (p ^ t / t.factorial) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = ((v.choose t : ℝ) * v.descFactorial (v - t) * 2 ^ hubEdgeCount t w) * p ^ t /
          v.factorial := by
        rw [← hfd]; field_simp
    _ ≤ ((v:ℝ) ^ (2 * (v - t)) * 2 ^ (t * (w - 1))) * p ^ t / v.factorial := by
        gcongr
    _ = (p * 2 ^ (w - 1)) ^ v / v.factorial *
          ((v:ℝ) ^ 2 / (p * 2 ^ (w - 1))) ^ (v - t) := by
        rw [div_mul_eq_mul_div, hub_yx_eq ht hp]; ring

/-- `∑_{t<v} x^{v-t} ≤ 2x` for `0 ≤ x ≤ 1/2`. -/
theorem geom_reflect_le {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (v : ℕ) :
    ∑ t ∈ Finset.range v, x ^ (v - t) ≤ 2 * x := by
  have h : ∀ t ∈ Finset.range v, x ^ (v - t) = x * x ^ (v - 1 - t) := by
    intro t ht
    have := Finset.mem_range.1 ht
    rw [← pow_succ']; congr 1; omega
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Finset.sum_range_reflect (fun j => x ^ j) v]
  have : ∑ j ∈ Finset.range v, x ^ j ≤ 2 :=
    (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hx hx2 j).trans (sum_geometric_two_le v)
  nlinarith

variable {n : ℕ}

/-- **Finite hub bound.** Let `2 ≤ w`, `2v = w(w+1) ≤ 2^w`, `1 ≤ k ≤ n`, `2v² ≤ k`, and put
`y = (k²/n) 2^{w-1}`, `x = v²/y`. If `2v² ≤ y` (i.e. `x ≤ 1/2`), then the hub statistic has
mean gap `μ > 0`, `Var_Q ≤ 4 x μ²` and `Var_P ≤ 8 x μ²`. -/
theorem hub_moment_bounds {k v w : ℕ} (hk : k ≤ n) (hk1 : 1 ≤ k) (hw : 2 ≤ w)
    (hv : 2 * v = w * (w + 1)) (hpow : w * (w + 1) ≤ 2 ^ w) (hvk : 2 * v ^ 2 ≤ k)
    (hy : 2 * (v:ℝ) ^ 2 ≤ (k:ℝ) ^ 2 / n * 2 ^ (w - 1)) :
    0 < meanGap (plantedGraphLaw n k hk) (nullGraphLaw n) (hubStat n v w) ∧
    graphVariance (nullGraphLaw n) (hubStat n v w) ≤
      4 * ((v:ℝ) ^ 2 / ((k:ℝ) ^ 2 / n * 2 ^ (w - 1))) *
        meanGap (plantedGraphLaw n k hk) (nullGraphLaw n) (hubStat n v w) ^ 2 ∧
    graphVariance (plantedGraphLaw n k hk) (hubStat n v w) ≤
      8 * ((v:ℝ) ^ 2 / ((k:ℝ) ^ 2 / n * 2 ^ (w - 1))) *
        meanGap (plantedGraphLaw n k hk) (nullGraphLaw n) (hubStat n v w) ^ 2 := by
  set p : ℝ := (k:ℝ) ^ 2 / n with hpdef
  set y : ℝ := p * 2 ^ (w - 1) with hydef
  set x : ℝ := (v:ℝ) ^ 2 / y with hxdef
  set B : ℝ := ((hubTemplate v w).card : ℝ) with hBdef
  have hn : 0 < n := by omega
  have hw1 : 1 ≤ w := by omega
  have hv1 : w + 1 ≤ v := by
    have : 2 * (w + 1) ≤ w * (w + 1) := Nat.mul_le_mul_right _ hw
    omega
  have hvpos : 1 ≤ v := by omega
  have hvk' : v ≤ k := by
    have : v ≤ v ^ 2 := Nat.le_self_pow (by norm_num) v
    omega
  have hvn : v ≤ n := hvk'.trans hk
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hppos : 0 < p := by positivity
  have hypos : 0 < y := by positivity
  have hvR : (1:ℝ) ≤ v := by exact_mod_cast hvpos
  have hxpos : 0 < x := by positivity
  have hxhalf : x ≤ 1 / 2 := by
    rw [hxdef, div_le_iff₀ hypos]; linarith
  have hv2 : (v:ℝ) ≤ (v:ℝ) ^ 2 := by nlinarith [hvR]
  have hvy : (v:ℝ) ≤ y := by linarith [sq_nonneg (v:ℝ)]
  -- block size `B ≥ 2^{m(v)}/2 = y^v / (2 p^v)`
  have hBge : (2:ℝ) ^ hubEdgeCount v w / 2 ≤ B := by
    have h := hubTemplate_card_ge hv1
    have h2v : (2 * v : ℝ) ≤ 2 ^ w := by
      have : 2 * v ≤ 2 ^ w := hv ▸ hpow
      exact_mod_cast this
    have : (v:ℝ) / 2 ^ w ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : (0:ℝ) ≤ 2 ^ hubEdgeCount v w := by positivity
    calc (2:ℝ) ^ hubEdgeCount v w / 2 = 2 ^ hubEdgeCount v w * (1 / 2) := by ring
      _ ≤ 2 ^ hubEdgeCount v w * (1 - v / 2 ^ w) :=
          mul_le_mul_of_nonneg_left (by linarith) h2
      _ ≤ _ := h
  have hm : (2:ℝ) ^ hubEdgeCount v w = ((2:ℝ) ^ (w - 1)) ^ v := by
    rw [← pow_mul]
    congr 1
    have h := hub_m_tri hw1 hv
    have : ((v * (w - 1) : ℕ) : ℝ) = v * ((w:ℝ) - 1) := by push_cast [Nat.cast_sub hw1]; ring
    have : hubEdgeCount v w = v * (w - 1) := by exact_mod_cast h.trans this.symm
    rw [this, mul_comm]
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hBge
  -- `c = C(k,v)²/C(n,v) ≥ p^v/(2 v!)`
  have hvv : v * (v - 1) ≤ 2 * k := by
    have : v * (v - 1) ≤ v * v := Nat.mul_le_mul_left v (Nat.sub_le v 1)
    have : v * v = v ^ 2 := (sq v).symm
    omega
  have hcv := choose_sq_div_ge hk (by omega) hvv
  have hhalf : (1/2:ℝ) ≤ 1 - (v:ℝ) * (v - 1) / k := by
    have hk2 : (2:ℝ) * v ^ 2 ≤ k := by exact_mod_cast hvk
    have : (v:ℝ) * (v - 1) / k ≤ 1 / 2 := by
      rw [div_le_iff₀ hkpos]; nlinarith
    linarith
  have hfac : (0:ℝ) < v.factorial := by exact_mod_cast Nat.factorial_pos v
  set c : ℝ := (k.choose v : ℝ) ^ 2 / n.choose v with hcdef
  have hc : (1/2) * (p ^ v / v.factorial) ≤ c :=
    le_trans (mul_le_mul_of_nonneg_right hhalf (by positivity)) hcv
  have hcB : y ^ v / v.factorial / 4 ≤ c * B := by
    have : y ^ v / v.factorial / 4 = ((1/2) * (p ^ v / v.factorial)) *
        ((2:ℝ) ^ hubEdgeCount v w / 2) := by
      rw [hm, hydef, mul_pow]; ring
    rw [this]
    exact mul_le_mul hc hBge (by positivity) ((by positivity : (0:ℝ) ≤ _).trans hc)
  -- moments
  obtain ⟨hgap, hvarQ⟩ := hub_null_moments (n := n) (w := w) hk hvpos
  have hcn : (0:ℝ) < n.choose v := by exact_mod_cast Nat.choose_pos hvn
  have hH : ((hubBlock n v w).card : ℝ) = n.choose v * B := by
    rw [card_hubBlock]; push_cast; ring
  set μ : ℝ := (k.choose v : ℝ) * B with hμdef
  have hgap' : meanGap (plantedGraphLaw n k hk) (nullGraphLaw n) (hubStat n v w) = μ := by
    rw [hgap, hH, hμdef]; field_simp
  have hckv : (0:ℝ) < k.choose v := by exact_mod_cast Nat.choose_pos hvk'
  have hμpos : 0 < μ := by positivity
  have hμ2 : μ ^ 2 = n.choose v * B * (c * B) := by
    rw [hμdef, hcdef]; field_simp
  rw [hgap']
  have hNB : (0:ℝ) < n.choose v * B := by positivity
  refine ⟨hμpos, ?_, ?_⟩
  · -- `Var_Q = C(n,v) B ≤ 4 x μ²`
    rw [hvarQ, hH, hμ2]
    have key : 1 ≤ 4 * x * (c * B) :=
      calc (1:ℝ) ≤ x * y ^ v / v.factorial := one_le_xy hvpos hvy
        _ = 4 * x * (y ^ v / v.factorial / 4) := by ring
        _ ≤ 4 * x * (c * B) := mul_le_mul_of_nonneg_left hcB (by positivity)
    calc (n.choose v : ℝ) * B = n.choose v * B * 1 := by ring
      _ ≤ n.choose v * B * (4 * x * (c * B)) := mul_le_mul_of_nonneg_left key hNB.le
      _ = 4 * x * (n.choose v * B * (c * B)) := by ring
  · -- `Var_P ≤ 8 x μ²`
    refine (hub_planted_variance hk hvpos hvk').trans ?_
    rw [hH, hμ2]
    have hterm : ∀ t ∈ range v, (v.choose t : ℝ) *
        ((k.choose t : ℝ) * 2 ^ hubEdgeCount t w * ((k.choose t : ℝ) / n.choose t)) ≤
        y ^ v / v.factorial * x ^ (v - t) := by
      intro t ht
      have htv : t < v := mem_range.1 ht
      have e : (v.choose t : ℝ) *
          ((k.choose t : ℝ) * 2 ^ hubEdgeCount t w * ((k.choose t : ℝ) / n.choose t)) =
          (v.choose t : ℝ) * 2 ^ hubEdgeCount t w * ((k.choose t : ℝ) ^ 2 / n.choose t) := by
        ring
      rw [e]
      exact hub_term_real hw1 hv htv.le hppos (choose_sq_div_le hk hn t)
    have hsum : ∑ t ∈ range v, (v.choose t : ℝ) *
        ((k.choose t : ℝ) * 2 ^ hubEdgeCount t w * ((k.choose t : ℝ) / n.choose t)) ≤
        y ^ v / v.factorial * (2 * x) := by
      refine (sum_le_sum hterm).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_reflect_le hxpos.le hxhalf v) (by positivity)
    calc (n.choose v : ℝ) * B * ∑ t ∈ range v, (v.choose t : ℝ) *
          ((k.choose t : ℝ) * 2 ^ hubEdgeCount t w * ((k.choose t : ℝ) / n.choose t))
        ≤ n.choose v * B * (y ^ v / v.factorial * (2 * x)) :=
          mul_le_mul_of_nonneg_left hsum hNB.le
      _ = n.choose v * B * (8 * x * (y ^ v / v.factorial / 4)) := by ring
      _ ≤ n.choose v * B * (8 * x * (c * B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcB (by positivity)) hNB.le
      _ = 8 * x * (n.choose v * B * (c * B)) := by ring

/-- Consequently the moment-separation ratio of the hub statistic is at least `1/(8x)`, and the
statistic is a nonconstant member of `T_W` for every `W ≥ w`. -/
theorem hub_ratio_finite {k v w : ℕ} (hk : k ≤ n) (hk1 : 1 ≤ k) (hw : 2 ≤ w)
    (hv : 2 * v = w * (w + 1)) (hpow : w * (w + 1) ≤ 2 ^ w) (hvk : 2 * v ^ 2 ≤ k)
    (hy : 2 * (v:ℝ) ^ 2 ≤ (k:ℝ) ^ 2 / n * 2 ^ (w - 1)) :
    (¬ ∃ c : ℝ, hubStat n v w = fun _ => c) ∧
    1 / (8 * ((v:ℝ) ^ 2 / ((k:ℝ) ^ 2 / n * 2 ^ (w - 1)))) ≤
      momentRatio (plantedGraphLaw n k hk) (nullGraphLaw n) (hubStat n v w) := by
  obtain ⟨hμ, hQ, hP⟩ := hub_moment_bounds hk hk1 hw hv hpow hvk hy
  set x := (v:ℝ) ^ 2 / ((k:ℝ) ^ 2 / n * 2 ^ (w - 1))
  set μ := meanGap (plantedGraphLaw n k hk) (nullGraphLaw n) (hubStat n v w)
  have hn : 0 < n := by omega
  have hxpos : 0 < x := by
    have : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by nlinarith)
    have : (0:ℝ) < k := by exact_mod_cast hk1
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have hQpos : 0 < graphVariance (nullGraphLaw n) (hubStat n v w) := by
    have := (hub_null_moments (n := n) (w := w) hk (show 1 ≤ v by nlinarith)).2
    rw [this, card_hubBlock]
    have hB : 0 < (hubTemplate v w).card := by
      by_contra h0
      have h0' : (hubTemplate v w).card = 0 := by omega
      have := (hub_moment_bounds hk hk1 hw hv hpow hvk hy).1
      rw [(hub_null_moments (n := n) (w := w) hk (show 1 ≤ v by nlinarith)).1, card_hubBlock,
        h0'] at this
      simp at this
    have : 0 < n.choose v := Nat.choose_pos (by nlinarith)
    positivity
  refine ⟨fun ⟨c, hc⟩ => ?_, ?_⟩
  · have h0 : graphVariance (nullGraphLaw n) (hubStat n v w) = 0 := by
      rw [hc, graphVariance_eq, graphMean_const, graphMean_const]; ring
    linarith
  · rw [momentRatio]
    have hmax : max (graphVariance (nullGraphLaw n) (hubStat n v w))
        (graphVariance (plantedGraphLaw n k hk) (hubStat n v w)) ≤ 8 * x * μ ^ 2 :=
      max_le (hQ.trans (by nlinarith [sq_nonneg μ])) hP
    have hmpos : 0 < max (graphVariance (nullGraphLaw n) (hubStat n v w))
        (graphVariance (plantedGraphLaw n k hk) (hubStat n v w)) :=
      lt_of_lt_of_le hQpos (le_max_left _ _)
    rw [le_div_iff₀ hmpos]
    calc 1 / (8 * x) * max _ _ ≤ 1 / (8 * x) * (8 * x * μ ^ 2) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = μ ^ 2 := by field_simp

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
