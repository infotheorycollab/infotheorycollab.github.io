import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.PairError
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.ScoreNormal
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.UniformConverse

/-! # Existence of good codes in the power ball -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

lemma blockScore_eq (P : ℝ) {n : ℕ} (o : Fin n → ℝ × ℝ) (g : Fin n → ℝ) :
    blockScore P o g = ∑ i, idens P (cfun P) (g i) (o i) := rfl

set_option maxHeartbeats 4000000 in
attribute [local irreducible] score blockScore in
/-- Maximal error of a shell code, for any truncation `c'` of the conditional capacity.  The last
factor `W` can be `1`, or `(1 + κ) / √n` when `c'` is the conditional capacity itself.  The decoder
does not use the outputs at zero gain. -/
theorem shell_code {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc2 : Integrable (fun h => cfun P h ^ 2) μH) :
    ∃ K > 0, ∃ N : ℕ, 4 ≤ N ∧ ∀ n, N ≤ n → ∀ M : ℕ, 1 ≤ M → ∀ (a : ℝ) (c' : ℝ → ℝ) (κ : ℝ),
      IsTrunc μH P c' κ → ∀ W : ℝ, (W = 1 ∨ (c' = cfun P ∧ W = (1 + κ) / √n)) →
      ∃ (enc : Fin M → Fin n → ℝ) (dec : (Fin n → ℝ × ℝ) → Fin M), Measurable dec ∧ Blind dec ∧
        (∀ m, ∑ i, enc m i ^ 2 ≤ n * P) ∧
        ∀ m, errorProb μH enc dec m ≤ Phi ((a - n * (∫ h, c' h ∂μH) + 1) / √(n * disp μH P c')) +
          K * (1 + κ) / √n + M * (K / √n * Real.exp (-a) * W) := by
  have hci : Integrable (cfun P) μH := by
    refine (hc2.add (integrable_const 1)).mono' (measurable_cfun P).aestronglyMeasurable
      (.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (cfun_nonneg hP h)]
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (cfun P h - 1)]
  obtain ⟨h1, h2, q, hh1, hq, hfreq⟩ := good_frequency hH
  obtain ⟨K1, hK1, hnorm⟩ := score_normal (μH := μH) hP
  obtain ⟨K3, hK3, hmom⟩ := shell_moments hP
  obtain ⟨K4, hK4, hpair⟩ := pair_error (μH := μH) hP (h2 := h2) hh1
  set β := bbar μH P with hβdef
  have hβ : 0 < β := bbar_pos hP hH
  have hPβ : P * β ≤ 1 / 2 := P_mul_bbar_le hP
  set a4 := afour μH P with ha4def
  have ha4 : 0 ≤ a4 := afour_nonneg hP
  set w0 := min (2 * P ^ 2 * bsq μH P) (P * β) with hw0
  have hw0p : 0 < w0 := lt_min (by have := bsq_pos hP hH; positivity) (by positivity)
  have hsw : 0 < √w0 := Real.sqrt_pos.2 hw0p
  set a2m := 2 * (∫ h, cfun P h ∂μH) / P + 3 / P with ha2m
  have hC0 : 0 ≤ ∫ h, cfun P h ∂μH := integral_nonneg fun h => cfun_nonneg hP h
  have ha2m0 : 0 ≤ a2m := by positivity
  set K2 := K1 / (w0 * √w0) with hK2
  have hK20 : 0 < K2 := by positivity
  set K5 := (a2m * (2 * P) + a4 * K3) / w0 + K2 * (1 + K3) + 1 / q with hK5
  have hK50 : 0 < K5 := by positivity
  set K6 := 16 * K4 / q with hK6
  have hK60 : 0 < K6 := by positivity
  set K7 := K6 * (1 + 2 / √w0 + 4 * K2 * (1 + K3)) with hK7
  have hK70 : 0 < K7 := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_ge (16 / q)
  refine ⟨2 * K5 + 4 * K7, by positivity, max N0 4, le_max_right _ _,
    fun n hn M hM a c' κ hc W hW => ?_⟩
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  have hqn : 16 ≤ q * n := by
    have : 16 / q ≤ n := hN0.trans (by exact_mod_cast (le_max_left _ _).trans hn)
    rwa [div_le_iff₀ hq, mul_comm] at this
  set r := √(n : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hn0
  have hr2 : r ^ 2 = n := Real.sq_sqrt hn0.le
  have hr1 : 1 ≤ r := by rw [hr, Real.le_sqrt' (by norm_num)]; linarith
  have hκ : 0 ≤ κ := (integral_nonneg fun h => pow_nonneg (hc.nonneg h) 3).trans hc.bound
  have := shellLaw_prob hP hn4
  set Q := shellLaw P n with hQ
  set Λ := blockLaw μH n with hΛ
  obtain ⟨i6, m6, i4, m4⟩ := hmom n hn4
  -- number of good observations required
  set m := ⌊q * n / 8⌋₊ with hm
  have hmle : (m : ℝ) ≤ q * n / 8 := Nat.floor_le (by positivity)
  have hmge : q * n / 16 ≤ m := by have := Nat.lt_floor_add_one (q * n / 8); linarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  -- normal approximation at a fixed shell word, for any truncation
  set S4 : (Fin n → ℝ) → ℝ := fun x => |∑ i, x i ^ 4 - 3 * n * P ^ 2| with hS4
  set S6 : (Fin n → ℝ) → ℝ := fun x => ∑ i, (1 + x i ^ 2) ^ 3 with hS6
  have hS60 (x) : 0 ≤ S6 x := Finset.sum_nonneg fun i _ => by positivity
  have key (d : ℝ → ℝ) (hd : IsTrunc μH P d κ) (x : Fin n → ℝ) (hx : x ∈ shell P n) :
      ∃ (σ μ0 : ℝ), 0 < σ ∧ √w0 * r ≤ σ ∧ n * (∫ h, d h ∂μH) - 1 ≤ μ0 ∧
        |σ ^ 2 - n * disp μH P d| ≤ a2m * (2 * P) + a4 * S4 x ∧ ∀ b,
        |Λ.real {ω | ∑ i, idens P d (x i) (received x ω i) ≤ b} - Phi ((b - μ0) / σ)| ≤
          K2 * (κ + S6 x / n) / r := by
    set v := n * disp μH P d + atwo μH P d * (energy x - n * P) +
      a4 * (∑ i, x i ^ 4 - 3 * n * P ^ 2) with hv
    have hvsum : v = ∑ i, (disp μH P d + atwo μH P d * (x i ^ 2 - P) +
        a4 * (x i ^ 4 - 3 * P ^ 2)) := by
      rw [hv]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, energy]
      ring
    have hvlow : w0 * n ≤ v := by
      rw [hvsum]
      calc w0 * n = ∑ _i : Fin n, w0 := by simp; ring
        _ ≤ _ := Finset.sum_le_sum fun i _ => (min_le_left _ _).trans (by
            rw [← variance_idens hP hd (x i)]; exact variance_idens_lower hP hd (x i))
    have hvpos : 0 < v := (by positivity : 0 < w0 * n).trans_le hvlow
    have hσlow : √w0 * r ≤ √v := by
      rw [hr, ← Real.sqrt_mul hw0p.le]; exact Real.sqrt_le_sqrt hvlow
    have hen : |energy x - n * P| ≤ 2 * P := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    refine ⟨√v, n * (∫ h, d h ∂μH) + β * (energy x - n * P), Real.sqrt_pos.2 hvpos, hσlow, ?_, ?_,
      fun b => ?_⟩
    · have : β * (-(2 * P)) ≤ β * (energy x - n * P) := by gcongr; linarith [hx.1]
      linarith
    · rw [Real.sq_sqrt hvpos.le]
      have e1 : v - n * disp μH P d = atwo μH P d * (energy x - n * P) +
          a4 * (∑ i, x i ^ 4 - 3 * n * P ^ 2) := by rw [hv]; ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha4]
      have := abs_atwo_le hP hd hci
      gcongr
    · refine (hnorm d κ hd n x _ (Real.sqrt_pos.2 hvpos) (Real.sq_sqrt hvpos.le) b).trans ?_
      have h3 : w0 * √w0 * (n * r) ≤ √v ^ 3 := by
        calc _ = (√w0 * r) ^ 3 := by
              rw [mul_pow, show √w0 ^ 3 = √w0 ^ 2 * √w0 by ring, Real.sq_sqrt hw0p.le,
                show r ^ 3 = r ^ 2 * r by ring, hr2]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hσlow 3
      have h4 := hS60 x
      calc _ ≤ K1 * (n * κ + S6 x) / (w0 * √w0 * (n * r)) := by gcongr
        _ = _ := by rw [hK2]; field_simp
  -- first error term
  set y := a - n * (∫ h, c' h ∂μH) + 1 with hy
  set F := Phi (y / √(n * disp μH P c')) with hF
  have hV' : P * β ≤ disp μH P c' := disp_lower hP hc
  have hVn : 0 < n * disp μH P c' := by
    have : 0 < P * β := by positivity
    have := this.trans_le hV'; positivity
  have hterm1 (x : Fin n → ℝ) (hx : x ∈ shell P n) :
      Λ.real {ω | ¬ (received x ω ∈ goodObs h1 h2 m n ∧ a < blockScore P (received x ω) x)} ≤
        F + ((a2m * (2 * P)) / (n * w0) + K2 * κ / r + 1 / (q * n) +
          a4 / (n * w0) * S4 x + K2 / (n * r) * S6 x) := by
    obtain ⟨σ, μ0, hσ, hσr, hμ0, hvar, hBE⟩ := key c' hc x hx
    have hsub : {ω | ¬ (received x ω ∈ goodObs h1 h2 m n ∧ a < blockScore P (received x ω) x)} ⊆
        {ω | ((goodSet h1 h2 (received x ω)).card : ℝ) < q * n} ∪
          {ω | ∑ i, idens P c' (x i) (received x ω i) ≤ a} := by
      intro ω hω
      by_cases hg : ((goodSet h1 h2 (received x ω)).card : ℝ) < q * n
      · exact Or.inl hg
      · refine Or.inr ?_
        have hmem : received x ω ∈ goodObs h1 h2 m n := by
          have h3 : (8 * m : ℝ) ≤ (goodSet h1 h2 (received x ω)).card := by
            push Not at hg; linarith
          show 8 * m ≤ _
          exact_mod_cast h3
        have h4 : blockScore P (received x ω) x ≤ a := by
          by_contra h; exact hω ⟨hmem, not_le.1 h⟩
        rw [blockScore_eq] at h4
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) h4
        unfold idens
        linarith [hc.le (received x ω i).1]
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    have h3 : Λ.real {ω | ((goodSet h1 h2 (received x ω)).card : ℝ) < q * n} ≤ 1 / (q * n) := by
      refine (hfreq n x).trans ?_
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      linarith [Real.add_one_le_exp (q * n)]
    have h4 := (abs_le.1 (hBE a)).2
    have h5 : Phi ((a - μ0) / σ) ≤ Phi (y / σ) := by
      apply Phi_mono; gcongr; rw [hy]; linarith
    have h6 := Phi_variance (y := y) (w := n * w0) (by positivity) hσ (Real.sqrt_pos.2 hVn) (by
        have := pow_le_pow_left₀ (by positivity) hσr 2
        rw [mul_pow, Real.sq_sqrt hw0p.le, hr2] at this; linarith) (by
        rw [Real.sq_sqrt hVn.le]
        gcongr
        exact (min_le_right _ _).trans hV')
    rw [Real.sq_sqrt hVn.le] at h6
    have h7 := (abs_le.1 h6).2
    have h8 : |σ ^ 2 - n * disp μH P c'| / (n * w0) ≤
        (a2m * (2 * P) + a4 * S4 x) / (n * w0) := by gcongr
    have h9 : (a2m * (2 * P) + a4 * S4 x) / (n * w0) =
      (a2m * (2 * P)) / (n * w0) + a4 / (n * w0) * S4 x := by ring
    have h10 : K2 * (κ + S6 x / n) / r = K2 * κ / r + K2 / (n * r) * S6 x := by field_simp
    rw [h10] at h4
    linarith
  set R : (Fin n → ℝ) → ℝ := fun x => (a2m * (2 * P)) / (n * w0) + K2 * κ / r + 1 / (q * n) +
    a4 / (n * w0) * S4 x + K2 / (n * r) * S6 x with hR
  have hR0 (x) : 0 ≤ R x := by
    have p1 := hS60 x
    have p2 : 0 ≤ S4 x := abs_nonneg _
    simp only [hR]; positivity
  have j1 : Integrable (fun x => (a2m * (2 * P)) / (n * w0) + K2 * κ / r + 1 / (q * n) +
      a4 / (n * w0) * S4 x) Q := (integrable_const _).add (i4.const_mul _)
  have hRi : Integrable R Q := j1.add (i6.const_mul _)
  have hint1 : ∫ x, R x ∂Q ≤ K5 * (1 + κ) / r := by
    simp only [hR]
    rw [integral_add j1 (i6.const_mul _), integral_add (integrable_const _) (i4.const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have t1 : a4 / (n * w0) * ∫ x, S4 x ∂Q ≤ a4 * K3 / w0 / r := by
      calc _ ≤ a4 / (n * w0) * (K3 * r) := by gcongr
        _ = _ := by rw [← hr2]; field_simp
    have t2 : K2 / (n * r) * ∫ x, S6 x ∂Q ≤ K2 * K3 / r := by
      calc _ ≤ K2 / (n * r) * (K3 * n) := by gcongr
        _ = _ := by field_simp
    have hrn : 1 / (n : ℝ) ≤ 1 / r := by
      apply one_div_le_one_div_of_le hr0; rw [← hr2]; nlinarith
    have t3 : (a2m * (2 * P)) / (n * w0) ≤ a2m * (2 * P) / w0 / r := by
      calc _ = a2m * (2 * P) / w0 * (1 / n) := by field_simp
        _ ≤ a2m * (2 * P) / w0 * (1 / r) := by gcongr
        _ = _ := by ring
    have t4 : 1 / (q * n) ≤ 1 / q / r := by
      calc _ = 1 / q * (1 / n) := by field_simp
        _ ≤ 1 / q * (1 / r) := by gcongr
        _ = _ := by ring
    have t5 : a2m * (2 * P) / w0 / r + K2 * κ / r + 1 / q / r + a4 * K3 / w0 / r + K2 * K3 / r ≤
        K5 * (1 + κ) / r := by
      rw [← add_div, ← add_div, ← add_div, ← add_div]
      gcongr
      have e1 : K5 = (a2m * (2 * P) / w0 + a4 * K3 / w0) + K2 * (1 + K3) + 1 / q := by
        rw [hK5]; ring
      have p1 : 0 ≤ (a2m * (2 * P) / w0 + a4 * K3 / w0) * κ := by positivity
      have p2 : 0 ≤ K2 * K3 * κ := by positivity
      have p3 : 0 ≤ 1 / q * κ := by positivity
      rw [e1]; nlinarith
    linarith
  -- second error term
  have hcoef : K4 * r / m ≤ K6 / r := by
    rw [div_le_div_iff₀ hm0 hr0]
    calc K4 * r * r = K4 * n := by rw [← hr2]; ring
      _ = K6 * (q * n / 16) := by rw [hK6]; field_simp
      _ ≤ K6 * m := by gcongr
  have hW1 : 0 ≤ W := by
    rcases hW with h | ⟨-, h⟩
    · rw [h]; norm_num
    · rw [h]; positivity
  have hYm (x : Fin n → ℝ) : Measurable fun ω => blockScore P (received x ω) x :=
    (measurable_blockScore P).comp (measurable_const.prodMk (measurable_received x))
  have hterm2 (x : Fin n → ℝ) (hx : x ∈ shell P n) :
      ∫ x', Λ.real {ω | received x ω ∈ goodObs h1 h2 m n ∧
        a < blockScore P (received x ω) x ∧
        blockScore P (received x ω) x ≤ blockScore P (received x ω) x'} ∂Q ≤
      K6 / r * Real.exp (-a) * (W * (1 + 2 / √w0) + 4 * K2 * W + 4 * K2 * W * (S6 x / n)) := by
    refine (hpair n m hn4 hm1 x a).trans ?_
    set J := ∫ ω, {ω | a < blockScore P (received x ω) x}.indicator
        (fun ω => Real.exp (-blockScore P (received x ω) x)) ω ∂Λ with hJ
    have hJ0 : 0 ≤ J := integral_nonneg fun ω => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    have hS6n : 0 ≤ S6 x / n := div_nonneg (hS60 x) hn0.le
    have hJb : J ≤ Real.exp (-a) * (W * (1 + 2 / √w0) + 4 * K2 * W + 4 * K2 * W * (S6 x / n)) := by
      rcases hW with h | ⟨hcc, h⟩
      · refine (exp_tail_integrable (μ := Λ) (hYm x) a).2.trans ?_
        rw [h]
        refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
        have : 0 ≤ 2 / √w0 := by positivity
        have : 0 ≤ 4 * K2 * 1 * (S6 x / n) := by positivity
        linarith
      · obtain ⟨σ, μ0, hσ, hσr, -, -, hBE⟩ := key c' hc x hx
        set er := K2 * (κ + S6 x / n) / r with her
        have her0 : 0 ≤ er := by positivity
        have hwin (j : ℕ) : Λ.real {ω | a + j < blockScore P (received x ω) x ∧
            blockScore P (received x ω) x ≤ a + j + 1} ≤ 1 / (√w0 * r) + 2 * er := by
          have hs (ω) : blockScore P (received x ω) x =
              ∑ i, idens P c' (x i) (received x ω i) := by rw [hcc, blockScore_eq]
          have hms (b : ℝ) : MeasurableSet {ω | blockScore P (received x ω) x ≤ b} :=
            measurableSet_le (hYm x) measurable_const
          have hdiff : {ω | a + j < blockScore P (received x ω) x ∧
              blockScore P (received x ω) x ≤ a + j + 1} =
              {ω | blockScore P (received x ω) x ≤ a + j + 1} \
                {ω | blockScore P (received x ω) x ≤ a + j} := by
            ext ω
            simp only [mem_ofPred_eq, mem_sdiff, not_le]
            exact and_comm
          rw [hdiff, measureReal_sdiff (fun ω hω => by
            have : blockScore P (received x ω) x ≤ a + j := hω
            show blockScore P (received x ω) x ≤ a + j + 1
            linarith) (hms _)]
          have b1 := (abs_le.1 (hBE (a + j + 1))).2
          have b2 := (abs_le.1 (hBE (a + j))).1
          simp only [← hs] at b1 b2
          have b3 := Phi_lipschitz (a := (a + j - μ0) / σ) (b := (a + j + 1 - μ0) / σ)
            (by apply div_le_div_of_nonneg_right _ hσ.le; linarith)
          have b4 : (a + j + 1 - μ0) / σ - (a + j - μ0) / σ = 1 / σ := by ring
          have b5 : 1 / σ ≤ 1 / (√w0 * r) := one_div_le_one_div_of_le (by positivity) hσr
          linarith
        refine (exp_tail_windows (μ := Λ) (hYm x) (by positivity) hwin).trans ?_
        rw [mul_comm 2 (Real.exp (-a)), mul_assoc]
        gcongr
        rw [h, her]
        have e1 : 2 * (1 / (√w0 * r) + 2 * (K2 * (κ + S6 x / n) / r)) =
            (2 / √w0 + 4 * K2 * κ + 4 * K2 * (S6 x / n)) / r := by field_simp; ring
        have e2 : (1 + κ) / r * (1 + 2 / √w0) + 4 * K2 * ((1 + κ) / r) +
            4 * K2 * ((1 + κ) / r) * (S6 x / n) =
            ((1 + κ) * (1 + 2 / √w0) + 4 * K2 * (1 + κ) + 4 * K2 * (1 + κ) * (S6 x / n)) / r := by
          field_simp
        rw [e1, e2]
        apply div_le_div_of_nonneg_right _ hr0.le
        have p1 : 0 ≤ 2 / √w0 := by positivity
        have p2 : 0 ≤ κ * (2 / √w0) := by positivity
        have p3 : 0 ≤ 4 * K2 * κ * (S6 x / n) := by positivity
        nlinarith
    calc _ ≤ K6 / r * J := by gcongr
      _ ≤ K6 / r * (Real.exp (-a) * (W * (1 + 2 / √w0) + 4 * K2 * W + 4 * K2 * W * (S6 x / n))) := by
          gcongr
      _ = _ := by ring
  have hint2 : ∫ x, ∫ x', Λ.real {ω | received x ω ∈ goodObs h1 h2 m n ∧
      a < blockScore P (received x ω) x ∧
      blockScore P (received x ω) x ≤ blockScore P (received x ω) x'} ∂Q ∂Q ≤
      K7 / r * Real.exp (-a) * W := by
    have j2 : Integrable (fun x => K6 / r * Real.exp (-a) * (W * (1 + 2 / √w0) + 4 * K2 * W +
        4 * K2 * W * (S6 x / n))) Q :=
      ((integrable_const _).add ((i6.div_const _).const_mul _)).const_mul _
    refine (integral_mono_of_nonneg
      (.of_forall fun x => integral_nonneg fun x' => measureReal_nonneg) j2 ?_).trans ?_
    · filter_upwards [shellLaw_ae] with x hx using hterm2 x hx
    rw [integral_const_mul, integral_add (integrable_const _) ((i6.div_const _).const_mul _),
      integral_const_mul, integral_div]
    simp only [integral_const, probReal_univ, one_smul]
    have t1 : (∫ x, S6 x ∂Q) / n ≤ K3 := by rw [div_le_iff₀ hn0]; exact m6
    calc _ ≤ K6 / r * Real.exp (-a) * (W * (1 + 2 / √w0) + 4 * K2 * W + 4 * K2 * W * K3) := by
          gcongr
      _ = _ := by rw [hK7]; ring
  have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  -- the random code with `2 M` messages, and its better half
  have hblind (x : Fin n → ℝ) (o o' : Fin n → ℝ × ℝ) (h : SameActive o o') :
      blockScore P o x = blockScore P o' x := by
    rw [blockScore_eq, blockScore_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨e1, e2⟩ := h i
    by_cases h0 : (o i).1 = 0
    · have h0' : (o' i).1 = 0 := e1 ▸ h0
      simp only [idens, sfun, h0, h0']; ring
    · rw [Prod.ext e1 (e2 h0)]
  obtain ⟨enc, dec, t, hdec, hbl, hB, ht0, herr, havg⟩ := exists_codebook (μH := μH)
    (by omega : 1 ≤ 2 * M) Q (measurable_blockScore P) hblind shellLaw_ae
    (measurableSet_goodObs h1 h2 m n) a hR0 hRi hterm1
  set ρ := K5 * (1 + κ) / r + 2 * M * (K7 / r * Real.exp (-a) * W) with hρ
  have hρ0 : 0 < ρ := by positivity
  have havg' : (∑ m, t m) / ((2 * M : ℕ) : ℝ) ≤ ρ := by
    refine havg.trans ?_
    push_cast
    exact add_le_add hint1 (mul_le_mul_of_nonneg_left hint2 (by positivity))
  obtain ⟨f, dec', hdec', hbl', herr'⟩ := keep_half hM hρ0 hdec hbl ht0 herr havg'
  refine ⟨fun j => enc (f j), dec', hdec', hbl', fun m => (hB (f m)).2, fun j => (herr' j).trans ?_⟩
  have g0 : 0 ≤ Real.exp (-a) * W := mul_nonneg (Real.exp_pos _).le hW1
  have g1 : 0 ≤ 2 * K5 * (M * (Real.exp (-a) * W)) / r := by positivity
  have g2 : 0 ≤ 4 * K7 * (1 + κ) / r := by positivity
  have g3 : (2 * K5 + 4 * K7) * (1 + κ) / r +
      M * ((2 * K5 + 4 * K7) / r * Real.exp (-a) * W) =
      2 * ρ + 2 * K5 * (M * (Real.exp (-a) * W)) / r + 4 * K7 * (1 + κ) / r := by
    rw [hρ]; ring
  linarith

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
