import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.BsmsConverse
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.BsmsAchieve

/-!
# The exact causal rate-distortion function of the binary symmetric Markov source

The reproduction alphabet `𝒴` is arbitrary (with measurable singletons).  It contains a copy `ι` of
`{0,1}` on which the distortion is Hamming distortion, and every symbol `y` satisfies
`d(0,y) + d(1,y) ≥ 1`.  The binary case is `𝒴 = Bool`, `ι = id`.
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

variable {Ω 𝒴 Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace Ξ]
  {X : ℕ → Ω → Bool} {p : ℝ}

/-- Distortions on `{0,1} × 𝒴` covered by the BSMS theorem. -/
structure IsHammingExt (d : Bool → 𝒴 → ℝ) (ι : Bool → 𝒴) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  embed : ∀ x y, d x (ι y) = hamming x y
  sum_ge : ∀ y, 1 ≤ d false y + d true y

omit [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒴] in
/-- The binary alphabet with Hamming distortion. -/
theorem isHammingExt_bool : IsHammingExt hamming id where
  nonneg x y := by unfold hamming; split_ifs <;> norm_num
  embed _ _ := rfl
  sum_ge y := by cases y <;> simp [hamming]

/-- The binary alphabet with an erasure symbol of cost `1/2`. -/
theorem isHammingExt_erasure :
    IsHammingExt (fun x (y : Option Bool) => y.elim (1 / 2) (hamming x)) some where
  nonneg x y := by cases y <;> simp [hamming]; split_ifs <;> norm_num
  embed _ _ := rfl
  sum_ge y := by
    cases y with
    | none => norm_num
    | some y => cases y <;> simp [hamming]

/-- The `k`-th linear piece of the curve. -/
noncomputable def bsmsPiece (p : ℝ) (k : ℕ) (D : ℝ) : ℝ :=
  (cornerD p (k + 1) - D) / (cornerD p (k + 1) - cornerD p k) * cornerR p k
    + (D - cornerD p k) / (cornerD p (k + 1) - cornerD p k) * cornerR p (k + 1)

lemma bsmsPiece_eq (hp : 0 < p) (hp2 : p < 1 / 2) {k : ℕ} (hk : 1 ≤ k) (D : ℝ) :
    bsmsPiece p k D = cornerR p k + chordSlope p k * cornerD p k - chordSlope p k * D := by
  have h := cornerD_lt hp hp2 hk (Nat.lt_succ_self k)
  have : cornerD p (k + 1) - cornerD p k ≠ 0 := by
    exact ne_of_gt (sub_pos.2 h)
  unfold bsmsPiece chordSlope
  field_simp
  ring

lemma four_p_le_chordSlope (hp : 0 < p) (hp2 : p < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    4 * p ≤ chordSlope p k := by
  refine le_of_tendsto (tendsto_chordSlope hp hp2) ?_
  filter_upwards [eventually_gt_atTop k] with m hm
  exact (chordSlope_lt hp hp2 hk hm).le

lemma cornerR_nonneg (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (k : ℕ) : 0 ≤ cornerR p k := by
  unfold cornerR
  have := binEntropy_nonneg (pk_nonneg hp hp2 k) ((pk_le hp hp2 k).trans (by norm_num))
  have := log_pos one_lt_two
  positivity

lemma tendsto_cornerR (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) : Tendsto (cornerR p) atTop (𝓝 0) := by
  refine squeeze_zero (cornerR_nonneg hp hp2) (fun k => ?_) tendsto_one_div_atTop_nhds_zero_nat
  unfold cornerR
  have h2 := log_pos one_lt_two
  gcongr
  rw [div_le_one h2]; exact binEntropy_le_log_two

/-- Tangent bound at the endpoint, upper side. -/
lemma cornerR_le_slope (hp : 0 < p) (hp2 : p < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    cornerR p k + chordSlope p k * cornerD p k ≤ chordSlope p k * (1 / 2) := by
  have h := (tendsto_cornerR hp.le hp2.le).add ((tendsto_cornerD hp hp2).const_mul (chordSlope p k))
  rw [zero_add] at h
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact corner_support hp hp2 hk hm

/-- Tangent bound at the endpoint, lower side. -/
lemma slope_le_cornerR (hp : 0 < p) (hp2 : p < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    4 * p * (1 / 2) ≤ cornerR p k + 4 * p * cornerD p k := by
  have h := (tendsto_cornerR hp.le hp2.le).add
    ((tendsto_chordSlope hp hp2).mul (tendsto_cornerD hp hp2))
  rw [zero_add] at h
  refine le_of_tendsto_of_tendsto h
    (((tendsto_chordSlope hp hp2).mul_const (cornerD p k)).const_add (cornerR p k)) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact corner_support hp hp2 hm hk

/-- **Converse for randomized causal coders.** -/
theorem bsms_converse (hX : IsBSMS μ p X) (hp : 0 < p) (hp2 : p < 1 / 2)
    {d : Bool → 𝒴 → ℝ} {ι : Bool → 𝒴} (hd : IsHammingExt d ι)
    (f : RandCausalCoder Bool 𝒴 Ξ) {U : Ω → Ξ} (hU : Measurable U)
    (hUX : ∀ t, IndepFun U (hist X t) μ) {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D)
    (hdist : avgDist μ d X (f.out X U) ≤ ENNReal.ofReal D) :
    ENNReal.ofReal (bsmsPiece p k D) ≤ rateBits μ (f.out X U) := by
  have h2 := log_pos one_lt_two
  have hs : 0 ≤ chordSlope p k := by linarith [four_p_le_chordSlope hp hp2 hk]
  set lam := chordSlope p k * log 2 with hlam
  set gam := (cornerR p k + chordSlope p k * cornerD p k) * log 2 with hgam
  have hl : 0 ≤ lam := by positivity
  have hDk : 0 ≤ cornerD p k := by
    have h1 : 0 ≤ cycErr p k := Finset.sum_nonneg fun i _ => pk_nonneg hp.le hp2.le i
    rw [cycErr_eq hp] at h1
    exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hk)
  have hg : 0 ≤ gam := by
    have := cornerR_nonneg hp.le hp2.le k; positivity
  have hsub : SubLagrangian p lam gam := by
    intro m hm
    have h := corner_support hp hp2 hk hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e : binEntropy (pk p m) = m * (cornerR p m * log 2) := by unfold cornerR; field_simp
    rw [e, cycErr_eq hp, hgam, hlam]
    have := mul_le_mul_of_nonneg_left h (mul_nonneg hm0.le h2.le)
    nlinarith
  have hind : ∀ t, IndepFun (fun ω => (X t ω, hist (f.out X U) (t + 1) ω))
      (fun ω => xor (X (t + 1) ω) (X t ω)) μ := by
    intro t
    refine f.indep_of (indepFun_prod_of_indep (measurable_hist hX.measurable _)
      (measurable_xor (hX.measurable _) (hX.measurable _)) hU (hX.indep t) ?_)
    have hm : Measurable (fun x : Fin (t + 2) → Bool =>
        ((fun i : Fin (t + 1) => x i.castSucc), xor (x (Fin.last _)) (x (Fin.last t).castSucc))) :=
      measurable_of_finite _
    exact (hUX (t + 2)).comp measurable_id hm
  have hlag := bsms_lagrangian hX (f.measurable_out hX.measurable hU) (f.countable_range_out X U)
    hp.le hp2.le hl hg hsub hind hd.nonneg hd.sum_ge
  have h3 : ENNReal.ofReal gam ≤ rateNats μ (f.out X U) + ENNReal.ofReal (lam * D) := by
    rw [ENNReal.ofReal_mul hl]
    exact hlag.trans (by gcongr)
  have h4 : ENNReal.ofReal (gam - lam * D) ≤ rateNats μ (f.out X U) := by
    rw [ENNReal.ofReal_sub _ (mul_nonneg hl hD)]
    exact tsub_le_iff_right.2 h3
  rw [rateBits_eq, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using h2))
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul' h2.le]
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) h4
  rw [bsmsPiece_eq hp hp2 hk]; ring

/-- Relabel the output of a binary causal coder. -/
def CausalCoder.relabel (f : CausalCoder Bool Bool) (ι : Bool → 𝒴) : CausalCoder Bool 𝒴 where
  enc t x := ι (f.enc t x)
  measurable_enc _ := measurable_of_finite _
  countable_range _ := Set.to_countable _

/-- **Exact attainment** on every linear piece, by a deterministic reveal-and-hold coder. -/
theorem bsms_attained (hX : IsBSMS μ p X) (hp : 0 < p) (hp2 : p < 1 / 2)
    {d : Bool → 𝒴 → ℝ} {ι : Bool → 𝒴} (hd : IsHammingExt d ι) {k : ℕ} (hk : 1 ≤ k) {D : ℝ}
    (h1 : cornerD p k ≤ D) (h2 : D ≤ cornerD p (k + 1)) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
      avgDist μ d X (((holdCoder (sched k α) (sched_zero k α)).relabel ι).out X)
        ≤ ENNReal.ofReal D ∧
      rateBits μ (((holdCoder (sched k α) (sched_zero k α)).relabel ι).out X)
        ≤ ENNReal.ofReal (bsmsPiece p k D) := by
  have h := cornerD_lt hp hp2 hk (Nat.lt_succ_self k)
  simp only [Nat.succ_eq_add_one] at h
  have hpos : 0 < cornerD p (k + 1) - cornerD p k := sub_pos.2 h
  set θ := (cornerD p (k + 1) - D) / (cornerD p (k + 1) - cornerD p k) with hθ
  have e1 : 1 - θ = (D - cornerD p k) / (cornerD p (k + 1) - cornerD p k) := by
    rw [hθ]; field_simp; ring
  obtain ⟨α, a0, a1, hA, hB⟩ := hold_achieves hX hp hp2 hk (θ := θ)
    (div_nonneg (by linarith) hpos.le) (by rw [hθ, div_le_one hpos]; linarith)
  refine ⟨α, a0, a1, ?_, ?_⟩
  · have e : avgDist μ d X (((holdCoder (sched k α) (sched_zero k α)).relabel ι).out X)
        = avgDist μ hamming X ((holdCoder (sched k α) (sched_zero k α)).out X) := by
      unfold avgDist
      congr 1; funext n
      congr 1
      refine Finset.sum_congr rfl fun t _ => lintegral_congr fun ω => ?_
      exact congrArg _ (hd.embed _ _)
    rw [e]
    refine hA.trans (le_of_eq ?_)
    congr 1
    rw [e1, hθ]; field_simp; ring
  · refine le_trans ?_ (hB.trans (le_of_eq ?_))
    · unfold rateBits
      refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
      gcongr
      refine discEntropy_comp_le (measurable_hist (CausalCoder.measurable_out _ hX.measurable) _)
        (Set.to_countable _) (measurable_hist (CausalCoder.measurable_out _ hX.measurable) _) ?_
        (fun v i => ι (v i)) fun ω => rfl
      exact countable_range_hist (CausalCoder.countable_range_out _ X) _
    · congr 1; rw [e1]; rfl

omit [IsProbabilityMeasure μ] [MeasurableSingletonClass 𝒴] in
lemma causalRD_le {𝒳 : Type*} [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} {d : 𝒳 → 𝒴 → ℝ} {D : ℝ}
    (f : CausalCoder 𝒳 𝒴) (hf : avgDist μ d X (f.out X) ≤ ENNReal.ofReal D) :
    causalRD μ X d D ≤ rateBits μ (f.out X) := iInf₂_le f hf

/-- **Theorem 1, the curve.** On `[D_k, D_{k+1}]` the operational causal rate-distortion function is
the chord between the period-`k` and period-`(k+1)` reveal-and-hold operating points. -/
theorem bsms_causalRD (hX : IsBSMS μ p X) (hp : 0 < p) (hp2 : p < 1 / 2)
    {d : Bool → 𝒴 → ℝ} {ι : Bool → 𝒴} (hd : IsHammingExt d ι) {k : ℕ} (hk : 1 ≤ k) {D : ℝ}
    (h1 : cornerD p k ≤ D) (h2 : D ≤ cornerD p (k + 1)) :
    causalRD μ X d D = ENNReal.ofReal (bsmsPiece p k D) := by
  apply le_antisymm
  · obtain ⟨α, -, -, hA, hB⟩ := bsms_attained hX hp hp2 hd hk h1 h2
    exact (causalRD_le _ hA).trans hB
  · refine le_iInf₂ fun f hf => ?_
    have hD : 0 ≤ D := by
      have h3 : 0 ≤ cycErr p k := Finset.sum_nonneg fun i _ => pk_nonneg hp.le hp2.le i
      rw [cycErr_eq hp] at h3
      exact (nonneg_of_mul_nonneg_right h3 (by exact_mod_cast hk)).trans h1
    have := bsms_converse (Ξ := Unit) hX hp hp2 hd f.toRand (U := fun _ => ()) measurable_const
      (fun t => indepFun_const_left () _) hk hD (by rwa [CausalCoder.toRand_out])
    rwa [CausalCoder.toRand_out] at this

omit [IsProbabilityMeasure μ] [MeasurableSingletonClass 𝒴] in
lemma causalRD_anti {𝒳 : Type*} [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} (d : 𝒳 → 𝒴 → ℝ) {D D' : ℝ}
    (h : D ≤ D') : causalRD μ X d D' ≤ causalRD μ X d D :=
  le_iInf₂ fun f hf => iInf₂_le f (hf.trans (ENNReal.ofReal_le_ofReal h))

lemma cornerD_lt_half (hp : 0 < p) (hp2 : p < 1 / 2) {k : ℕ} (hk : 1 ≤ k) : cornerD p k < 1 / 2 := by
  refine (cornerD_lt hp hp2 hk (Nat.lt_succ_self k)).trans_le (ge_of_tendsto (tendsto_cornerD hp hp2) ?_)
  filter_upwards [eventually_gt_atTop (k + 1)] with m hm
  exact (cornerD_lt hp hp2 (by omega) hm).le

/-- `R_c(1/2) = 0`. -/
theorem bsms_causalRD_half (hX : IsBSMS μ p X) (hp : 0 < p) (hp2 : p < 1 / 2)
    {d : Bool → 𝒴 → ℝ} {ι : Bool → 𝒴} (hd : IsHammingExt d ι) : causalRD μ X d (1 / 2) = 0 := by
  have h : ∀ k : ℕ, 1 ≤ k → causalRD μ X d (1 / 2) ≤ ENNReal.ofReal (cornerR p k) := by
    intro k hk
    refine (causalRD_anti d (cornerD_lt_half hp hp2 hk).le).trans ?_
    rw [bsms_causalRD hX hp hp2 hd hk le_rfl (cornerD_lt hp hp2 hk (Nat.lt_succ_self k)).le,
      bsmsPiece_eq hp hp2 hk]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have ht : Tendsto (fun k => ENNReal.ofReal (cornerR p k)) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_cornerR hp.le hp2.le)
    rw [ENNReal.ofReal_zero] at h0; exact h0
  refine le_antisymm (ge_of_tendsto ht ?_) bot_le
  filter_upwards [eventually_ge_atTop 1] with k hk using h k hk

/-- The linear pieces cover `[0, 1/2)`. -/
lemma exists_piece (hp : 0 < p) (hp2 : p < 1 / 2) {D : ℝ} (h0 : 0 ≤ D) (h1 : D < 1 / 2) {K : ℕ}
    (hK : 1 ≤ K) (hKD : cornerD p K ≤ D) :
    ∃ k, K ≤ k ∧ cornerD p k ≤ D ∧ D ≤ cornerD p (k + 1) := by
  classical
  have hex : ∃ m, K < m ∧ D < cornerD p m :=
    ((eventually_gt_atTop K).and ((tendsto_cornerD hp hp2).eventually_const_lt h1)).exists
  obtain ⟨h2, h3⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    rcases eq_or_lt_of_le (show K ≤ Nat.find hex - 1 by omega) with h | h
    · rw [← h] at hcon; linarith
    · exact Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) ⟨h, hcon⟩
  · rw [Nat.sub_add_cancel (by omega)]; exact h3.le

lemma cornerD_one' (hp : 0 < p) : cornerD p 1 = 0 := cornerD_one.resolve_right hp.ne'

/-- **Theorem 1, the zero-rate slope.** -/
theorem bsms_endpoint_slope (hX : IsBSMS μ p X) (hp : 0 < p) (hp2 : p < 1 / 2)
    {d : Bool → 𝒴 → ℝ} {ι : Bool → 𝒴} (hd : IsHammingExt d ι) :
    Tendsto (fun D : ℝ => (causalRD μ X d D).toReal / (1 / 2 - D)) (𝓝[<] (1 / 2)) (𝓝 (4 * p)) := by
  rw [tendsto_order]
  have main : ∀ K : ℕ, 1 ≤ K → ∀ᶠ D : ℝ in 𝓝[<] (1 / 2),
      4 * p ≤ (causalRD μ X d D).toReal / (1 / 2 - D)
        ∧ (causalRD μ X d D).toReal / (1 / 2 - D) ≤ chordSlope p K := by
    intro K hK
    have hev : ∀ᶠ D : ℝ in 𝓝[<] (1 / 2), D ∈ Set.Ioo (cornerD p K) (1 / 2) :=
      Ioo_mem_nhdsLT (cornerD_lt_half hp hp2 hK)
    filter_upwards [hev] with D hD
    have hK0 : 0 ≤ cornerD p K := by
      rcases eq_or_lt_of_le hK with h | h
      · rw [← h, cornerD_one' hp]
      · have := cornerD_lt hp hp2 le_rfl h; rw [cornerD_one' hp] at this; exact this.le
    obtain ⟨k, hKk, h1, h2⟩ := exists_piece hp hp2 (hK0.trans hD.1.le) hD.2 hK hD.1.le
    have hk := hK.trans hKk
    have hpos : 0 < 1 / 2 - D := sub_pos.2 hD.2
    have a1 := cornerR_le_slope hp hp2 hk
    have a2 := slope_le_cornerR hp hp2 hk
    have a3 := four_p_le_chordSlope hp hp2 hk
    have a4 : chordSlope p k ≤ chordSlope p K := by
      rcases eq_or_lt_of_le hKk with h | h
      · rw [h]
      · exact (chordSlope_lt hp hp2 hK h).le
    have a5 : 4 * p * (1 / 2 - D) ≤ bsmsPiece p k D := by
      have b1 := slope_le_cornerR hp hp2 (k := k + 1) (by omega)
      have hlt := cornerD_lt hp hp2 hk (Nat.lt_succ_self k)
      simp only [Nat.succ_eq_add_one] at hlt
      have hq : 0 < cornerD p (k + 1) - cornerD p k := sub_pos.2 hlt
      have c0 : 0 ≤ (cornerD p (k + 1) - D) / (cornerD p (k + 1) - cornerD p k) :=
        div_nonneg (by linarith) hq.le
      have c1 : 0 ≤ (D - cornerD p k) / (cornerD p (k + 1) - cornerD p k) :=
        div_nonneg (by linarith) hq.le
      have e : 4 * p * (1 / 2 - D)
          = (cornerD p (k + 1) - D) / (cornerD p (k + 1) - cornerD p k)
              * (4 * p * (1 / 2) - 4 * p * cornerD p k)
            + (D - cornerD p k) / (cornerD p (k + 1) - cornerD p k)
              * (4 * p * (1 / 2) - 4 * p * cornerD p (k + 1)) := by
        field_simp; ring
      rw [e]; unfold bsmsPiece
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) c0)
        (mul_le_mul_of_nonneg_left (by linarith) c1)
    have a6 : bsmsPiece p k D ≤ chordSlope p k * (1 / 2 - D) := by
      rw [bsmsPiece_eq hp hp2 hk]; linarith
    have a7 : 0 ≤ bsmsPiece p k D := le_trans (by positivity) a5
    rw [bsms_causalRD hX hp hp2 hd hk h1 h2, ENNReal.toReal_ofReal a7]
    refine ⟨(le_div_iff₀ hpos).2 a5, ((div_le_iff₀ hpos).2 a6).trans a4⟩
  constructor
  · intro c hc
    filter_upwards [main 1 le_rfl] with D hD
    exact hc.trans_le hD.1
  · intro c hc
    obtain ⟨K, hK1, hK2⟩ := ((eventually_ge_atTop 1).and
      ((tendsto_chordSlope hp hp2).eventually_lt_const hc)).exists
    filter_upwards [main K hK1] with D hD
    exact hD.2.trans_lt hK2

/-- `h₂(x)` in bits. -/
noncomputable def h2 (x : ℝ) : ℝ := binEntropy x / log 2

lemma cornerD_two (hp : 0 < p) : cornerD p 2 = p / 2 := by
  unfold cornerD; field_simp; ring

/-- **Theorem 1, the initial segment** `[0, p/2]`. -/
theorem bsms_initial (hX : IsBSMS μ p X) (hp : 0 < p) (hp2 : p < 1 / 2)
    {d : Bool → 𝒴 → ℝ} {ι : Bool → 𝒴} (hd : IsHammingExt d ι) {D : ℝ} (h0 : 0 ≤ D)
    (h1 : D ≤ p / 2) :
    causalRD μ X d D
      = ENNReal.ofReal (h2 p - (2 * h2 p - h2 (2 * p * (1 - p))) / p * D) := by
  rw [bsms_causalRD hX hp hp2 hd le_rfl (by rw [cornerD_one' hp]; exact h0)
    (by rw [show (1 + 1 : ℕ) = 2 from rfl, cornerD_two hp]; exact h1)]
  congr 1
  unfold bsmsPiece
  rw [show (1 + 1 : ℕ) = 2 from rfl, cornerD_two hp, cornerD_one' hp]
  have e1 : cornerR p 1 = h2 p := by
    unfold cornerR h2 pk; rw [show (1 - (1 - 2 * p) ^ 1) / 2 = p by ring]; simp
  have e2 : cornerR p 2 = h2 (2 * p * (1 - p)) / 2 := by
    unfold cornerR h2 pk
    rw [show (1 - (1 - 2 * p) ^ 2) / 2 = 2 * p * (1 - p) by ring]; norm_num
  rw [e1, e2, sub_zero, sub_zero]
  have hp' := hp.ne'
  field_simp
  ring

/-- The alphabet condition is necessary: a symbol with `d(0,e) + d(1,e) < 1` gives rate zero at a
distortion strictly below `1/2`. -/
theorem bsms_alphabet_condition_necessary (hX : IsBSMS μ p X) {d : Bool → 𝒴 → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (e : 𝒴) (he : d false e + d true e < 1) :
    ∃ D < (1 / 2 : ℝ), causalRD μ X d D = 0 := by
  refine ⟨(d false e + d true e) / 2, by linarith, le_antisymm ?_ bot_le⟩
  let f : CausalCoder Bool 𝒴 := ⟨fun _ _ => e, fun _ => measurable_const, fun _ => by
    exact (Set.countable_singleton e).mono (by rintro _ ⟨x, rfl⟩; rfl)⟩
  have hmarg : ∀ t, μ.real (X t ⁻¹' {true}) = 1 / 2 := by
    intro t
    induction t with
    | zero => exact hX.init
    | succ t ih =>
      have hY : ∀ _ : ℕ, Measurable (fun _ : Ω => e) := fun _ => measurable_const
      have hind : IndepFun (fun ω => (X t ω, hist (fun (_ : ℕ) (_ : Ω) => e) (t + 1) ω))
          (fun ω => xor (X (t + 1) ω) (X t ω)) μ := by
        have hm : Measurable (fun x : Fin (t + 1) → Bool => (x (Fin.last t), fun _ : Fin (t + 1) => e)) :=
          measurable_of_finite _
        exact (hX.indep t).comp hm measurable_id
      have h := mass_step hX (Y := fun _ _ => e) hY t hind (fun _ => e)
      have hu : hist (fun (_ : ℕ) (_ : Ω) => e) (t + 1) ⁻¹' {fun _ => e} = Set.univ := by
        ext ω; simp [hist]; rfl
      unfold mass at h
      rw [hu, Set.univ_inter, Set.univ_inter, Set.univ_inter, ih] at h
      have h3 := bool_split (μ := μ) hX.measurable t Set.univ
      rw [Set.univ_inter, Set.univ_inter, probReal_univ, ih] at h3
      rw [h]; linear_combination (-p) * h3
  refine (causalRD_le f ?_).trans ?_
  · unfold avgDist
    have hI : ∀ t, ∫⁻ ω, ENNReal.ofReal (d (X t ω) (f.out X t ω)) ∂μ
        = ENNReal.ofReal ((d false e + d true e) / 2) := by
      intro t
      have h1 := lintegral_add_compl (μ := μ) (fun ω => ENNReal.ofReal (d (X t ω) e))
        (hX.measurable t (measurableSet_singleton true))
      have h2 : (X t ⁻¹' {true})ᶜ = X t ⁻¹' {false} := by ext ω; simp
      have h3 : ∀ b, ∫⁻ ω in X t ⁻¹' {b}, ENNReal.ofReal (d (X t ω) e) ∂μ
          = ENNReal.ofReal (d b e) * μ (X t ⁻¹' {b}) := by
        intro b
        rw [← setLIntegral_const]
        refine setLIntegral_congr_fun (hX.measurable t (measurableSet_singleton b)) fun ω hω => ?_
        have : X t ω = b := hω
        simp only [this]
      have h4 := bool_split (μ := μ) hX.measurable t Set.univ
      rw [Set.univ_inter, Set.univ_inter, probReal_univ, hmarg] at h4
      rw [h2, h3, h3, ← ofReal_measureReal (μ := μ) (s := X t ⁻¹' {true}),
        ← ofReal_measureReal (μ := μ) (s := X t ⁻¹' {false}), hmarg,
        show μ.real (X t ⁻¹' {false}) = 1 / 2 by linarith, ← ENNReal.ofReal_mul (hd _ _),
        ← ENNReal.ofReal_mul (hd _ _), ← ENNReal.ofReal_add
          (mul_nonneg (hd _ _) (by norm_num)) (mul_nonneg (hd _ _) (by norm_num))] at h1
      show ∫⁻ ω, ENNReal.ofReal (d (X t ω) e) ∂μ = _
      rw [← h1]; congr 1; ring
    simp_rw [hI, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine limsup_le_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [mul_comm, ENNReal.mul_div_cancel_right (by exact_mod_cast (by omega : n ≠ 0))
      (ENNReal.natCast_ne_top n)]
  · unfold rateBits
    have : ∀ n, discEntropy μ (hist (f.out X) n) = 0 := fun n => discEntropy_const (fun _ => e)
    simp [this]

end InfoTheory.PaperProofs.CausalRdGaussMarkov
