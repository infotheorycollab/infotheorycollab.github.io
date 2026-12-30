import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperGauss
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CitedInputs

/-!
# Theorem 5: the weak-privacy Poisson-Gaussian crossover
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

lemma tendsto_of_sandwich {a b c : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (hab : ∀ j, a j ≤ b j) (hbc : ∀ j, b j ≤ c j)
    (ha : L ≤ liminf a atTop) (hc : limsup c atTop ≤ L) :
    Tendsto a atTop (𝓝 L) ∧ Tendsto b atTop (𝓝 L) ∧ Tendsto c atTop (𝓝 L) := by
  have h1 : liminf a atTop ≤ liminf b atTop := liminf_le_liminf (Eventually.of_forall hab)
  have h2 : liminf b atTop ≤ liminf c atTop := liminf_le_liminf (Eventually.of_forall hbc)
  have h3 : limsup a atTop ≤ limsup b atTop := limsup_le_limsup (Eventually.of_forall hab)
  have h4 : limsup b atTop ≤ limsup c atTop := limsup_le_limsup (Eventually.of_forall hbc)
  exact ⟨tendsto_of_le_liminf_of_limsup_le ha (h3.trans (h4.trans hc)),
    tendsto_of_le_liminf_of_limsup_le (ha.trans h1) (h4.trans hc),
    tendsto_of_le_liminf_of_limsup_le (ha.trans (h1.trans h2)) hc⟩

/-- Theorem 5(2) along general sample-size sequences. -/
theorem weak_poisson_seq {k : ℕ} (hk : 2 ≤ k) {N : ℕ → ℕ} {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hN : Tendsto N atTop atTop)
    (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop) {lam : ℝ} (hl : 0 ≤ lam)
    (hlam : Tendsto (fun j => (N j : ℝ) / Real.exp (ε j)) atTop (𝓝 lam)) :
    Tendsto (fun j => (N j : ℝ≥0∞) * ldpRisk k (ε j) (N j)) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * VP lam)) ∧
    Tendsto (fun j => (N j : ℝ≥0∞) * ssRisk k (ε j) (N j)) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * VP lam)) ∧
    Tendsto (fun j => (N j : ℝ≥0∞) * rrRisk k (ε j) (N j)) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * VP lam)) := by
  refine tendsto_of_sandwich (fun j => mul_le_mul_right (ldpRisk_le_ssRisk (hε j).le _) _)
    (fun j => mul_le_mul_right (ssRisk_le_rrRisk hk _ _) _) ?_ (rr_upper_poisson (by omega) hN hE hl hlam)
  have h := weak_lower_poisson (k - 1) hε hN hE hl hlam
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h

/-- Theorem 5(3) along general sample-size sequences. -/
theorem weak_gauss_seq {k : ℕ} (hk : 2 ≤ k) {N : ℕ → ℕ} {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hN : Tendsto N atTop atTop)
    (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop)
    (hlam : Tendsto (fun j => (N j : ℝ) / Real.exp (ε j)) atTop atTop) :
    Tendsto (fun j => ENNReal.ofReal (Hn (ε j) (N j)) * ldpRisk k (ε j) (N j)) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * V1e)) ∧
    Tendsto (fun j => ENNReal.ofReal (Hn (ε j) (N j)) * ssRisk k (ε j) (N j)) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * V1e)) ∧
    Tendsto (fun j => ENNReal.ofReal (Hn (ε j) (N j)) * rrRisk k (ε j) (N j)) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * V1e)) := by
  refine tendsto_of_sandwich (fun j => mul_le_mul_right (ldpRisk_le_ssRisk (hε j).le _) _)
    (fun j => mul_le_mul_right (ssRisk_le_rrRisk hk _ _) _) ?_ (rr_upper_gauss (by omega) hN hE hlam)
  have h := weak_lower_gauss (k - 1) hε hN hE hlam
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h

/-! ### Part 4: universal optimality of randomized response -/

lemma ratio_of_scaled {s x y : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (hL0 : L ≠ 0) (hLt : L ≠ ∞) (hs0 : ∀ᶠ j in atTop, s j ≠ 0)
    (hst : ∀ j, s j ≠ ∞) (hx : Tendsto (fun j => s j * x j) atTop (𝓝 L)) (hy : Tendsto (fun j => s j * y j) atTop (𝓝 L)) :
    Tendsto (fun j => x j / y j) atTop (𝓝 1) := by
  have h := ENNReal.Tendsto.div hx (Or.inl hL0) hy (Or.inl hLt)
  rw [ENNReal.div_self hL0 hLt] at h
  refine h.congr' ?_
  filter_upwards [hs0] with j hj
  exact ENNReal.mul_div_mul_left _ _ hj (hst j)

/-- Theorem 5(4) along general sample-size sequences. -/
theorem weak_universal_seq {k : ℕ} (hk : 2 ≤ k) {N : ℕ → ℕ} {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hN : Tendsto N atTop atTop)
    (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop) :
    Tendsto (fun j => rrRisk k (ε j) (N j) / ldpRisk k (ε j) (N j)) atTop (𝓝 1) := by
  have hd0 : ((k - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k - 1 ≠ 0)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨c, -, φ, hφ, hc⟩ := isCompact_univ.tendsto_subseq
    (fun j => mem_univ (ENNReal.ofReal ((N (ns j) : ℝ) / Real.exp (ε (ns j)))))
  refine ⟨φ, ?_⟩
  have hsub : Tendsto (fun j => ns (φ j)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hN' := hN.comp hsub
  have hE' := hE.comp hsub
  have hnn : ∀ j, 0 ≤ (N (ns (φ j)) : ℝ) / Real.exp (ε (ns (φ j))) := fun j => by positivity
  have hNpos : ∀ᶠ j in atTop, 0 < N (ns (φ j)) := hN'.eventually_gt_atTop 0
  by_cases hct : c = ∞
  · rw [hct] at hc
    have hlam : Tendsto (fun j => (N (ns (φ j)) : ℝ) / Real.exp (ε (ns (φ j)))) atTop atTop := by
      rw [← ENNReal.tendsto_ofReal_nhds_top]; exact hc
    have h := weak_gauss_seq hk (fun j => hε (ns (φ j))) hN' hE' hlam
    refine ratio_of_scaled (mul_ne_zero hd0 V1e_pos.ne') (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) V1e_ne_top) ?_
      (fun j => ENNReal.ofReal_ne_top) h.2.2 h.1
    filter_upwards [(Hn_tendsto hN' hE').eventually_gt_atTop 0] with j hj
    exact (ENNReal.ofReal_pos.mpr hj).ne'
  · have hlam : Tendsto (fun j => (N (ns (φ j)) : ℝ) / Real.exp (ε (ns (φ j)))) atTop (𝓝 c.toReal) := by
      have := (ENNReal.tendsto_toReal hct).comp hc
      refine this.congr fun j => ?_
      exact ENNReal.toReal_ofReal (hnn j)
    have hl : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    have h := weak_poisson_seq hk (fun j => hε (ns (φ j))) hN' hE' hl hlam
    have hV0 : VP c.toReal ≠ 0 := ((ENNReal.ofReal_pos.mpr (by norm_num)).trans_le (half_le_VP hl)).ne'
    refine ratio_of_scaled (mul_ne_zero hd0 hV0) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (VP_ne_top hl)) ?_
      (fun j => ENNReal.natCast_ne_top _) h.2.2 h.1
    filter_upwards [hNpos] with j hj
    exact_mod_cast hj.ne'

/-! ### Part 1: diagonal sequences -/

/-- Privacy level with `n/E = λ + 1/(n+1)` for large `n`. -/
noncomputable def diagE (lam : ℝ) (n : ℕ) : ℝ := max 2 ((n:ℝ) / (lam + 1 / ((n:ℝ) + 1)))

lemma diagE_tendsto {lam : ℝ} (hl : 0 ≤ lam) : Tendsto (diagE lam) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) / (lam + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by linarith)
  refine tendsto_atTop_mono (fun n => ?_) h1
  refine le_trans ?_ (le_max_right _ _)
  have h2 : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) ?_
  have : 1 / ((n:ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  linarith

lemma diagE_ratio {lam : ℝ} (hl : 0 ≤ lam) : ∀ᶠ n : ℕ in atTop, (n:ℝ) / diagE lam n = lam + 1 / ((n:ℝ) + 1) := by
  filter_upwards [(diagE_tendsto hl).eventually_gt_atTop 2, eventually_gt_atTop 0] with n hn hn0
  have h2 : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  have h3 : diagE lam n = (n:ℝ) / (lam + 1 / ((n:ℝ) + 1)) := by
    unfold diagE at hn ⊢
    rcases max_choice (2:ℝ) ((n:ℝ) / (lam + 1 / ((n:ℝ) + 1))) with h | h
    · rw [h] at hn; exact absurd hn (lt_irrefl _)
    · exact h
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  rw [h3, div_div_cancel₀ hn']

/-- **Diagonal approximation** of the Poisson profile by binary randomized response risks. -/
theorem diag_seq (l : ℕ → ℝ) (hl : ∀ r, 0 ≤ l r) :
    ∃ (N : ℕ → ℕ) (ε : ℕ → ℝ), (∀ r, 0 < ε r) ∧ Tendsto N atTop atTop ∧ Tendsto (fun r => Real.exp (ε r)) atTop atTop ∧
      (∀ r, |(N r : ℝ) / Real.exp (ε r) - l r| ≤ 1 / ((r:ℝ) + 1)) ∧
      (∀ r, (N r : ℝ≥0∞) * rrRisk 2 (ε r) (N r) ≠ ∞) ∧
      ∀ r, |((N r : ℝ≥0∞) * rrRisk 2 (ε r) (N r)).toReal - (VP (l r)).toReal| ≤ 1 / ((r:ℝ) + 1) := by
  have key : ∀ r : ℕ, ∃ (n : ℕ) (e : ℝ), 0 < e ∧ r ≤ n ∧ (r:ℝ) ≤ Real.exp e ∧ |(n:ℝ) / Real.exp e - l r| ≤ 1 / ((r:ℝ) + 1) ∧
      (n : ℝ≥0∞) * rrRisk 2 e n ≠ ∞ ∧ |((n : ℝ≥0∞) * rrRisk 2 e n).toReal - (VP (l r)).toReal| ≤ 1 / ((r:ℝ) + 1) := by
    intro r
    have hrpos : (0:ℝ) < 1 / ((r:ℝ) + 1) := by positivity
    have hE2 : ∀ n, 2 ≤ diagE (l r) n := fun n => le_max_left _ _
    let ε : ℕ → ℝ := fun n => Real.log (diagE (l r) n)
    have hexp : ∀ n, Real.exp (ε n) = diagE (l r) n := fun n => Real.exp_log (by linarith [hE2 n])
    have hε : ∀ n, 0 < ε n := fun n => Real.log_pos (by linarith [hE2 n])
    have hE : Tendsto (fun n => Real.exp (ε n)) atTop atTop := by simp only [hexp]; exact diagE_tendsto (hl r)
    have hrat : Tendsto (fun n : ℕ => (n:ℝ) / Real.exp (ε n)) atTop (𝓝 (l r)) := by
      have h1 : Tendsto (fun n : ℕ => l r + 1 / ((n:ℝ) + 1)) atTop (𝓝 (l r)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (l r)
      refine h1.congr' ?_
      filter_upwards [diagE_ratio (hl r)] with n hn
      rw [hexp, hn]
    have h := (weak_poisson_seq (k := 2) le_rfl (N := fun n => n) hε tendsto_id hE (hl r) hrat).2.2
    simp only [show ((2 - 1 : ℕ) : ℝ≥0∞) = 1 by norm_num, one_mul] at h
    have h2 := (ENNReal.tendsto_toReal (VP_ne_top (hl r))).comp h
    have h3 := (Metric.tendsto_nhds.mp h2 _ hrpos)
    have h4 := (Metric.tendsto_nhds.mp hrat _ hrpos)
    have h5 : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) * rrRisk 2 (ε n) n ≠ ∞ :=
      (h.eventually_lt_const (VP_ne_top (hl r)).lt_top).mono fun n hn => hn.ne
    obtain ⟨n, h6, h7, h8, h9, h10⟩ := (h3.and (h4.and (h5.and ((eventually_ge_atTop r).and (hE.eventually_ge_atTop (r:ℝ)))))).exists
    exact ⟨n, ε n, hε n, h9, h10, by rw [← Real.dist_eq]; exact h7.le, h8, by rw [← Real.dist_eq]; exact h6.le⟩
  choose N ε h1 h2 h3 h4 h5 h6 using key
  exact ⟨N, ε, h1, tendsto_atTop_mono h2 tendsto_id, tendsto_atTop_mono h3 tendsto_natCast_atTop_atTop, h4, h5, h6⟩

lemma tendsto_of_abs_le {u v : ℕ → ℝ} {L : ℝ} (h : ∀ r, |u r - v r| ≤ 1 / ((r:ℝ) + 1)) (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto v atTop (𝓝 L) := by
  have h1 : Tendsto (fun r => u r - v r) atTop (𝓝 0) :=
    squeeze_zero_norm (fun r => by rw [Real.norm_eq_abs]; exact h r) tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := hu.sub h1
  rw [sub_zero] at h2
  exact h2.congr fun r => by ring

/-- `V_P` is continuous on `[0, ∞)`. -/
theorem VP_continuousOn : ContinuousOn (fun lam => (VP lam).toReal) (Ici 0) := by
  intro x hx
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hu1 : Tendsto u atTop (𝓝 x) := hu.mono_right nhdsWithin_le_nhds
  have hu2 : ∀ᶠ r in atTop, u r ∈ Ici (0:ℝ) := hu.eventually self_mem_nhdsWithin
  let l : ℕ → ℝ := fun r => max (u r) 0
  have hl : Tendsto l atTop (𝓝 x) := by
    have := hu1.max (tendsto_const_nhds (x := (0:ℝ))); rwa [max_eq_left hx] at this
  obtain ⟨N, ε, h1, h2, h3, h4, h5, h6⟩ := diag_seq l fun r => le_max_right _ _
  have h7 : Tendsto (fun r => (N r : ℝ) / Real.exp (ε r)) atTop (𝓝 x) :=
    tendsto_of_abs_le (fun r => by rw [abs_sub_comm]; exact h4 r) hl
  have h8 := (weak_poisson_seq (k := 2) le_rfl h1 h2 h3 hx h7).2.2
  simp only [show ((2 - 1 : ℕ) : ℝ≥0∞) = 1 by norm_num, one_mul] at h8
  have h9 := tendsto_of_abs_le h6 ((ENNReal.tendsto_toReal (VP_ne_top hx)).comp h8)
  refine h9.congr' ?_
  filter_upwards [hu2] with r hr
  simp only [l, Function.comp]; rw [max_eq_left hr]

/-- `V_P(λ)/√λ → V₁`. -/
theorem VP_asymptotic : Tendsto (fun lam => (VP lam).toReal / Real.sqrt lam) atTop (𝓝 V1) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  let l : ℕ → ℝ := fun r => max (u r) 1
  have hl1 : ∀ r, 1 ≤ l r := fun r => le_max_right _ _
  have hl0 : ∀ r, 0 < l r := fun r => one_pos.trans_le (hl1 r)
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun r => le_max_left _ _) hu
  obtain ⟨N, ε, h1, h2, h3, h4, h5, h6⟩ := diag_seq l fun r => (hl0 r).le
  set ρ : ℕ → ℝ := fun r => (N r : ℝ) / Real.exp (ε r) with hρ
  have hsmall : ∀ r : ℕ, 1 / ((r:ℝ) + 1) ≤ 1 := fun r => by
    rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ r := Nat.cast_nonneg r; linarith
  have hρt : Tendsto ρ atTop atTop := by
    refine tendsto_atTop_mono (fun r => ?_) (tendsto_atTop_add_const_right _ (-1) hl)
    have := (abs_le.mp (h4 r)).1; have := hsmall r; simp only [hρ]; linarith
  have h7 := (weak_gauss_seq (k := 2) le_rfl h1 h2 h3 hρt).2.2
  simp only [show ((2 - 1 : ℕ) : ℝ≥0∞) = 1 by norm_num, one_mul] at h7
  have h8 := (ENNReal.tendsto_toReal V1e_ne_top).comp h7
  -- `ρ/l → 1`
  have hli : Tendsto (fun r => 1 / l r) atTop (𝓝 0) := hl.const_div_atTop 1
  have hr1 : Tendsto (fun r => ρ r / l r) atTop (𝓝 1) := by
    have h9 : Tendsto (fun r => ρ r / l r - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun r => ?_) hli
      have e : ρ r / l r - 1 = (ρ r - l r) / l r := by field_simp [(hl0 r).ne']
      rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (hl0 r)]
      exact div_le_div_of_nonneg_right ((h4 r).trans (hsmall r)) (hl0 r).le
    simpa using h9.add_const 1
  have hr2 : Tendsto (fun r => Real.sqrt (ρ r / l r)) atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp hr1
    rwa [Real.sqrt_one] at this
  have hr3 : Tendsto (fun r => Real.exp (ε r) / (Real.exp (ε r) + -1)) atTop (𝓝 1) := tendsto_Eratio h3 (-1)
  have h9 := (h8.mul hr2).mul hr3
  rw [mul_one, mul_one] at h9
  -- identify the limit expression with `N R / √l`
  have h10 : Tendsto (fun r => ((N r : ℝ≥0∞) * rrRisk 2 (ε r) (N r)).toReal / Real.sqrt (l r)) atTop (𝓝 V1) := by
    refine h9.congr' ?_
    filter_upwards [h2.eventually_gt_atTop 0, h3.eventually_gt_atTop 1] with r hr hr'
    have hNr : (0:ℝ) < N r := by exact_mod_cast hr
    have hH : 0 ≤ Hn (ε r) (N r) := by
      unfold Hn; exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (Real.sqrt_nonneg _)
    simp only [Function.comp, hρ]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hH, ENNReal.toReal_natCast]
    generalize (rrRisk 2 (ε r) (N r)).toReal = R
    rw [Real.sqrt_div (by positivity), Real.sqrt_div hNr.le, Hn]
    have s1 : 0 < Real.sqrt (N r : ℝ) := Real.sqrt_pos.mpr hNr
    have s2 : 0 < Real.sqrt (Real.exp (ε r)) := Real.sqrt_pos.mpr (Real.exp_pos _)
    have s3 : 0 < Real.sqrt (l r) := Real.sqrt_pos.mpr (hl0 r)
    have q1 : (N r : ℝ) = Real.sqrt (N r) * Real.sqrt (N r) := (Real.mul_self_sqrt hNr.le).symm
    have q2 : Real.exp (ε r) = Real.sqrt (Real.exp (ε r)) * Real.sqrt (Real.exp (ε r)) := (Real.mul_self_sqrt (Real.exp_pos _).le).symm
    have hE1 : Real.exp (ε r) + -1 ≠ 0 := by linarith
    have hE2 : Real.exp (ε r) - 1 = Real.exp (ε r) + -1 := by ring
    rw [hE2]
    generalize Real.exp (ε r) + -1 = z at *
    generalize Real.sqrt (N r : ℝ) = x at *
    generalize Real.sqrt (Real.exp (ε r)) = y at *
    rw [q1, q2]; field_simp
  have h11 : Tendsto (fun r => (VP (l r)).toReal / Real.sqrt (l r)) atTop (𝓝 V1) := by
    refine tendsto_of_abs_le (fun r => ?_) h10
    rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (hl1 r))).trans (h6 r)
  refine h11.congr' ?_
  filter_upwards [hu.eventually_ge_atTop 1] with r hr
  simp only [l, Function.comp]; rw [max_eq_left hr]

/-! ### `V_P(0) = 1/2` from sharp binomial estimation -/

lemma phi_le_binKL {n : ℕ} (hn : 0 < n) {p e : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (he0 : 0 < e) (he1 : e < 1) :
    phi (n * p) (n * e) ≤ n * binKL p e := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  rw [phi_homog hnr]
  refine mul_le_mul_of_nonneg_left ?_ hnr.le
  have h2 := phi_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr he1)
  have h3 : ∀ x y : ℝ, phi x y = x * Real.log (x / y) - x + y := by
    intro x y
    by_cases hx : x = 0
    · subst hx; simp [phi_zero]
    · unfold phi; rw [if_neg hx]
  rw [h3] at h2 ⊢
  unfold binKL; linarith

theorem VP_zero_le (hcite : BinomialKLUpper) : VP 0 ≤ ENNReal.ofReal (1 / 2) := by
  have hc : ∀ c : ℝ, 1 / 2 < c → VP 0 ≤ ENNReal.ofReal c := by
    intro c hc
    have hc0 : 0 ≤ c := by linarith
    rw [VP_eq_iSup_bayes le_rfl]
    refine iSup_le fun M => iSup_le fun θ => iSup_le fun w => iSup_le fun hw => ?_
    have hθ : ∀ l, 0 ≤ (θ l : ℝ) := fun l => (θ l).2
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hcite c hc)
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge (∑ l, (θ l : ℝ))
    let N : ℕ → ℕ := fun i => i + (n₀ + n₁ + 1)
    have hN : Tendsto N atTop atTop := tendsto_add_atTop_nat _
    have hNpos : ∀ i, (0:ℝ) < N i := fun i => by exact_mod_cast (show 0 < i + (n₀ + n₁ + 1) by omega)
    have hle : ∀ i l, (θ l : ℝ) ≤ N i := by
      intro i l
      have h1 := Finset.single_le_sum (fun l _ => hθ l) (Finset.mem_univ l)
      have h2 : (n₁:ℝ) ≤ N i := by exact_mod_cast (show n₁ ≤ i + (n₀ + n₁ + 1) by omega)
      linarith
    have hq0 : ∀ i l, 0 ≤ (θ l : ℝ) / N i := fun i l => div_nonneg (hθ l) (hNpos i).le
    have hq1 : ∀ i l, (θ l : ℝ) / N i ≤ 1 := fun i l => (div_le_one (hNpos i)).mpr (hle i l)
    have hF := poisson_le_liminf_binG hN (q := fun i l => (θ l : ℝ) / N i) (r := fun l => 0 + (θ l : ℝ))
      (fun l => by simpa using hθ l) hq0 hq1 (fun l => by
        refine tendsto_const_nhds.congr fun i => ?_
        rw [zero_add, mul_div_cancel₀ _ (hNpos i).ne']) hθ w
    refine (bayes_le_tsum_gG (P := fun l => poi (0 + θ l)) (g := fun l m => poiP (0 + θ l) m)
      (fun l m => poiP_nonneg (by simpa using hθ l) m) (fun l m => poi_singleton (by simpa using hθ l) m)
      (fun l => inferInstance) hθ w hw).trans (hF.trans ?_)
    refine liminf_le_of_le (by isBoundedDefault) fun x hx => ?_
    obtain ⟨i, hi⟩ := hx.exists
    refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨est, he, hr⟩ := hn₀ (N i) (by show n₀ ≤ i + (n₀ + n₁ + 1); omega)
    have hNi : 0 < N i := by exact_mod_cast hNpos i
    calc binG (N i) (fun l => (θ l : ℝ) / N i) (fun l => (θ l : ℝ)) (fun l => w l)
        ≤ ∑ m ∈ Finset.range (N i + 1), ∑ l, ((w l : ℝ) * binP (N i) ((θ l : ℝ) / N i) m) * phi (θ l) (N i * est m) :=
          Finset.sum_le_sum fun m _ => gG_le hθ (fun l => mul_nonneg (w l).coe_nonneg (binP_nonneg (hq0 i l) (hq1 i l) m))
            (mul_pos (hNpos i) (he m).1)
      _ = ∑ l, (w l : ℝ) * binE (N i) ((θ l : ℝ) / N i) (fun m => phi (θ l) (N i * est m)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [binE, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ∑ l, (w l : ℝ) * c := by
          refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (w l).coe_nonneg
          refine le_trans ?_ (hr ((θ l : ℝ) / N i) (hq0 i l) (hq1 i l))
          rw [← binE_const_mul]
          refine binE_mono (hq0 i l) (hq1 i l) fun m => ?_
          have := phi_le_binKL hNi (hq0 i l) (hq1 i l) (he m).1 (he m).2
          rwa [mul_div_cancel₀ _ (hNpos i).ne'] at this
      _ = c := by
          rw [← Finset.sum_mul, ← NNReal.coe_sum, hw]; simp
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / 2 + 1 / ((n:ℝ) + 1))) atTop (𝓝 (ENNReal.ofReal (1 / 2 + 0))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add _)
  rw [add_zero] at h1
  exact ge_of_tendsto' h1 fun n => hc _ (by
    have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    linarith)

/-! ### Printed statement -/

/-- **Theorem 5(1): properties of `V_P`.** The value at zero uses the cited sharp binomial KL bound. -/
theorem weak_privacy_part1 (hcite : BinomialKLUpper) :
    (∀ lam, 0 ≤ lam → VP lam ≠ ∞ ∧ 1 / 2 ≤ (VP lam).toReal) ∧
    ContinuousOn (fun lam => (VP lam).toReal) (Ici 0) ∧
    MonotoneOn (fun lam => (VP lam).toReal) (Ici 0) ∧
    (VP 0).toReal = 1 / 2 ∧
    Tendsto (fun lam => (VP lam).toReal / Real.sqrt lam) atTop (𝓝 V1) := by
  refine ⟨fun lam hl => ⟨VP_ne_top hl, half_le_VP_real hl⟩, VP_continuousOn, fun x hx y hy hxy =>
    ENNReal.toReal_mono (VP_ne_top hy) (VP_mono hx hxy), le_antisymm ?_ (half_le_VP_real le_rfl), VP_asymptotic⟩
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (VP_zero_le hcite)

/-- **Theorem 5(2): bounded false reports.** -/
theorem weak_privacy_part2 {k : ℕ} (hk : 2 ≤ k) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hE : Tendsto (fun n => Real.exp (ε n)) atTop atTop) {lam : ℝ} (hl : 0 ≤ lam)
    (hlam : Tendsto (fun n : ℕ => (n : ℝ) / Real.exp (ε n)) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ldpRisk k (ε n) n) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * VP lam)) ∧
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ssRisk k (ε n) n) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * VP lam)) ∧
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * rrRisk k (ε n) n) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * VP lam)) :=
  weak_poisson_seq hk (N := fun n => n) hε tendsto_id hE hl hlam

/-- **Theorem 5(3): diverging false reports.** Here `Hn ε n = √n (e^ε - 1)/√(e^ε)` is the paper's `H_{n,2}`. -/
theorem weak_privacy_part3 {k : ℕ} (hk : 2 ≤ k) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hE : Tendsto (fun n => Real.exp (ε n)) atTop atTop)
    (hlam : Tendsto (fun n : ℕ => (n : ℝ) / Real.exp (ε n)) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Hn (ε n) n) * ldpRisk k (ε n) n) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal V1)) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal (Hn (ε n) n) * ssRisk k (ε n) n) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal V1)) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal (Hn (ε n) n) * rrRisk k (ε n) n) atTop (𝓝 (((k - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal V1)) := by
  rw [ofReal_V1]
  exact weak_gauss_seq hk (N := fun n => n) hε tendsto_id hE hlam

/-- **Theorem 5(4): universal weak-privacy optimality of randomized response.** -/
theorem weak_privacy_part4 {k : ℕ} (hk : 2 ≤ k) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hE : Tendsto (fun n => Real.exp (ε n)) atTop atTop) :
    Tendsto (fun n : ℕ => rrRisk k (ε n) n / ldpRisk k (ε n) n) atTop (𝓝 1) :=
  weak_universal_seq hk (N := fun n => n) hε tendsto_id hE

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
