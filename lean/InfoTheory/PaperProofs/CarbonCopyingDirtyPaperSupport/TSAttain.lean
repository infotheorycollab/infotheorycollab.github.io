import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.HighInr

/-!
# Optimal power-allocated time-sharing (Proposition `prop:ts`, attainment and strictness)

`tsVal a b λ P₁ P₂ = min(λ/2 log₂(1 + P₁/a), (1-λ)/2 log₂(1 + P₂/b))` and
`Rts P a b` is its supremum over `λ ∈ (0,1)`, `P₁, P₂ ≥ 0`, `λP₁ + (1-λ)P₂ ≤ P`
(equation (Rts)).  Attainment is proved by compactness of the energy simplex
`{(λ, E₁, E₂) : λ ∈ [0,1], E₁, E₂ ≥ 0, E₁ + E₂ ≤ P}`.
-/

open Real Set Filter Topology

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

/-- Time-sharing objective (bits). -/
noncomputable def tsVal (a b l P1 P2 : ℝ) : ℝ :=
  min (l / 2 * logb 2 (1 + P1 / a)) ((1 - l) / 2 * logb 2 (1 + P2 / b))

/-- Feasible time-sharing parameters. -/
def tsFeasible (P l P1 P2 : ℝ) : Prop :=
  l ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ P1 ∧ 0 ≤ P2 ∧ l * P1 + (1 - l) * P2 ≤ P

/-- The set of achievable time-sharing values. -/
def tsSet (P a b : ℝ) : Set ℝ :=
  {x | ∃ l P1 P2, tsFeasible P l P1 P2 ∧ x = tsVal a b l P1 P2}

/-- Optimal power-allocated time-sharing rate `R_TS` (bits), equation (Rts). -/
noncomputable def Rts (P a b : ℝ) : ℝ := sSup (tsSet P a b)

/-- Per-user energy rate `ψ_c(λ, E) = λ ln(1 + E/(λc))` (nats); `ψ_c(0, E) = 0`. -/
noncomputable def psiE (c l E : ℝ) : ℝ := l * Real.log (1 + E / (l * c))

/-- The energy simplex. -/
def simplexS (P : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (Icc 0 1 ×ˢ (Icc 0 P ×ˢ Icc 0 P)) ∩ {z | z.2.1 + z.2.2 ≤ P}

/-- Objective on the energy simplex (nats, without the factor `1/2`). -/
noncomputable def Jfun (a b : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  min (psiE a z.1 z.2.1) (psiE b (1 - z.1) z.2.2)

section
variable {P a b c : ℝ}

lemma simplexS_compact : IsCompact (simplexS P) := by
  apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
  exact isClosed_le (continuous_snd.fst.add continuous_snd.snd) continuous_const

/-- The squeeze function `g(λ) = λ ln(λc + P) - (λc) ln(λc)/c`. -/
noncomputable def gSq (c P l : ℝ) : ℝ := l * Real.log (l * c + P) - (l * c) * Real.log (l * c) / c

lemma gSq_continuousAt_zero (hc : 0 < c) (hP : 0 < P) : ContinuousAt (gSq c P) 0 := by
  unfold gSq
  apply ContinuousAt.sub
  · apply continuousAt_id.mul
    apply ContinuousAt.log ((continuousAt_id.mul continuousAt_const).add continuousAt_const)
    simp; exact hP.ne'
  · apply ContinuousAt.div_const
    exact (Real.continuous_mul_log.comp (continuous_id.mul continuous_const)).continuousAt

lemma psiE_le_gSq (hc : 0 < c) (hP : 0 < P) {l E : ℝ} (hl : 0 ≤ l) (hE0 : 0 ≤ E) (hE : E ≤ P) :
    psiE c l E ≤ gSq c P l := by
  unfold psiE gSq
  rcases eq_or_lt_of_le hl with h | h
  · subst h; simp
  · have hlc : 0 < l * c := by positivity
    have e : Real.log (1 + P / (l * c)) = Real.log (l * c + P) - Real.log (l * c) := by
      rw [show 1 + P / (l * c) = (l * c + P) / (l * c) by field_simp, Real.log_div (by positivity)
        hlc.ne']
    have hmono : Real.log (1 + E / (l * c)) ≤ Real.log (1 + P / (l * c)) := by
      apply Real.log_le_log (by positivity)
      have := div_le_div_of_nonneg_right hE hlc.le; linarith
    have : l * Real.log (1 + E / (l * c)) ≤ l * Real.log (1 + P / (l * c)) :=
      mul_le_mul_of_nonneg_left hmono hl
    rw [e] at this
    have e2 : l * (Real.log (l * c + P) - Real.log (l * c)) =
        l * Real.log (l * c + P) - l * c * Real.log (l * c) / c := by field_simp
    linarith

lemma psiE_nonneg {c l E : ℝ} (hc : 0 < c) (hl : 0 ≤ l) (hE0 : 0 ≤ E) : 0 ≤ psiE c l E := by
  unfold psiE
  apply mul_nonneg hl
  apply Real.log_nonneg
  have : 0 ≤ E / (l * c) := by positivity
  linarith

/-- `ψ_c` is continuous on `[0,1] × [0,P]`. -/
lemma psiE_continuousOn (hc : 0 < c) (hP : 0 < P) :
    ContinuousOn (fun p : ℝ × ℝ => psiE c p.1 p.2) (Icc 0 1 ×ˢ Icc 0 P) := by
  intro p hp
  obtain ⟨⟨hl0, hl1⟩, ⟨hE0, hE1⟩⟩ := hp
  rcases eq_or_lt_of_le hl0 with h | h
  · -- boundary `λ = 0`: squeeze between `0` and `g(λ)`
    have hval : psiE c p.1 p.2 = 0 := by unfold psiE; rw [← h]; simp
    rw [ContinuousWithinAt, hval]
    have hg : Tendsto (fun q : ℝ × ℝ => gSq c P q.1) (𝓝[Icc 0 1 ×ˢ Icc 0 P] p) (𝓝 0) := by
      have h0 : gSq c P 0 = 0 := by unfold gSq; simp
      have := (gSq_continuousAt_zero hc hP).tendsto
      rw [h0] at this
      have hfst : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝[Icc 0 1 ×ˢ Icc 0 P] p) (𝓝 0) := by
        rw [h]; exact (continuous_fst.tendsto p).mono_left nhdsWithin_le_nhds
      exact this.comp hfst
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact psiE_nonneg hc hq.1.1 hq.2.1
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact psiE_le_gSq hc hP hq.1.1 hq.2.1 hq.2.2
  · -- interior `λ > 0`: ordinary continuity
    apply ContinuousAt.continuousWithinAt
    have hlc : p.1 * c ≠ 0 := by positivity
    have harg : 1 + p.2 / (p.1 * c) ≠ 0 := by
      have : 0 ≤ p.2 / (p.1 * c) := by positivity
      linarith
    have hin : ContinuousAt (fun q : ℝ × ℝ => 1 + q.2 / (q.1 * c)) p :=
      continuousAt_const.add
        (continuous_snd.continuousAt.div (continuous_fst.continuousAt.mul continuousAt_const) hlc)
    have hlog := hin.log harg
    show ContinuousAt (fun q : ℝ × ℝ => q.1 * Real.log (1 + q.2 / (q.1 * c))) p
    exact continuous_fst.continuousAt.mul hlog

lemma Jfun_continuousOn (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) :
    ContinuousOn (Jfun a b) (simplexS P) := by
  have hmap1 : MapsTo (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (simplexS P) (Icc 0 1 ×ˢ Icc 0 P) := by
    intro z hz
    exact Set.mk_mem_prod hz.1.1 hz.1.2.1
  have hmap2 : MapsTo (fun z : ℝ × ℝ × ℝ => (1 - z.1, z.2.2)) (simplexS P)
      (Icc 0 1 ×ˢ Icc 0 P) := by
    intro z hz
    have h0 : 0 ≤ z.1 := hz.1.1.1
    have h1 : z.1 ≤ 1 := hz.1.1.2
    exact Set.mk_mem_prod ⟨by linarith, by linarith⟩ hz.1.2.2
  have hc1 : ContinuousOn (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (simplexS P) :=
    (continuous_fst.prodMk continuous_snd.fst).continuousOn
  have hc2 : ContinuousOn (fun z : ℝ × ℝ × ℝ => (1 - z.1, z.2.2)) (simplexS P) :=
    ((continuous_const.sub continuous_fst).prodMk continuous_snd.snd).continuousOn
  have hf := (psiE_continuousOn ha hP).comp hc1 hmap1
  have hg := (psiE_continuousOn hb hP).comp hc2 hmap2
  refine ContinuousOn.congr (hf.inf hg) ?_
  intro z _
  rfl

/-- `tsVal` in nats: `tsVal · ln 2 = ½ J(λ, λP₁, (1-λ)P₂)`. -/
lemma tsVal_eq_Jfun (ha : 0 < a) (hb : 0 < b) {l P1 P2 : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    tsVal a b l P1 P2 = Jfun a b (l, l * P1, (1 - l) * P2) / (2 * Real.log 2) := by
  obtain ⟨hl0, hl1⟩ := hl
  have h1l : 0 < 1 - l := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold tsVal Jfun psiE
  simp only
  have e1 : l * P1 / (l * a) = P1 / a := by field_simp
  have e2 : (1 - l) * P2 / ((1 - l) * b) = P2 / b := by field_simp
  rw [e1, e2]
  simp only [Real.logb]
  rw [← min_div_div_right (by positivity)]
  congr 1 <;> ring

/-- Proposition `prop:ts`, attainment: the supremum (Rts) is attained at an interior point
with `λ* ∈ (0,1)`, `P₁*, P₂* > 0`, and `R_TS > 0`. -/
theorem Rts_attained (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) :
    ∃ l P1 P2, l ∈ Ioo (0 : ℝ) 1 ∧ 0 < P1 ∧ 0 < P2 ∧ tsFeasible P l P1 P2 ∧
      IsGreatest (tsSet P a b) (tsVal a b l P1 P2) ∧ Rts P a b = tsVal a b l P1 P2 ∧
      0 < Rts P a b := by
  have hne : (simplexS P).Nonempty := ⟨(1 / 2, P / 2, P / 2), by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩,
      ?_⟩
    show P / 2 + P / 2 ≤ P; linarith⟩
  obtain ⟨z, hzS, hzmax⟩ := simplexS_compact.exists_isMaxOn hne (Jfun_continuousOn ha hb hP)
  obtain ⟨l, E1, E2⟩ := z
  obtain ⟨⟨⟨hl0, hl1⟩, ⟨hE10, hE1P⟩, ⟨hE20, hE2P⟩⟩, hsum⟩ := hzS
  simp only [mem_setOf_eq] at hsum
  simp only at hl0 hl1 hE10 hE1P hE20 hE2P
  -- the maximum is positive
  have hhalf : (1 / 2, P / 2, P / 2) ∈ simplexS P :=
    ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩,
      show P / 2 + P / 2 ≤ P by linarith⟩
  have hJhalf : 0 < Jfun a b (1 / 2, P / 2, P / 2) := by
    unfold Jfun psiE
    simp only
    apply lt_min
    · apply mul_pos (by norm_num); apply Real.log_pos
      have : 0 < P / 2 / (1 / 2 * a) := by positivity
      linarith
    · apply mul_pos (by norm_num); apply Real.log_pos
      have : 0 < P / 2 / ((1 - 1 / 2) * b) := by positivity
      linarith
  have hJpos : 0 < Jfun a b (l, E1, E2) := lt_of_lt_of_le hJhalf (hzmax hhalf)
  -- interior point
  have hJ : Jfun a b (l, E1, E2) = min (psiE a l E1) (psiE b (1 - l) E2) := rfl
  have hl0' : 0 < l := by
    rcases eq_or_lt_of_le hl0 with h | h
    · exfalso
      have h0 : psiE a l E1 = 0 := by rw [← h]; simp [psiE]
      have := min_le_left (psiE a l E1) (psiE b (1 - l) E2)
      linarith
    · exact h
  have hl1' : l < 1 := by
    rcases eq_or_lt_of_le hl1 with h | h
    · exfalso
      have h0 : psiE b (1 - l) E2 = 0 := by rw [h]; simp [psiE]
      have := min_le_right (psiE a l E1) (psiE b (1 - l) E2)
      linarith
    · exact h
  have hE1pos : 0 < E1 := by
    rcases eq_or_lt_of_le hE10 with h | h
    · exfalso
      have h0 : psiE a l E1 = 0 := by rw [← h]; simp [psiE]
      have := min_le_left (psiE a l E1) (psiE b (1 - l) E2)
      linarith
    · exact h
  have hE2pos : 0 < E2 := by
    rcases eq_or_lt_of_le hE20 with h | h
    · exfalso
      have h0 : psiE b (1 - l) E2 = 0 := by rw [← h]; simp [psiE]
      have := min_le_right (psiE a l E1) (psiE b (1 - l) E2)
      linarith
    · exact h
  have hlI : l ∈ Ioo (0 : ℝ) 1 := ⟨hl0', hl1'⟩
  have h1l : 0 < 1 - l := by linarith
  have hlne : l ≠ 0 := hl0'.ne'
  have h1lne : 1 - l ≠ 0 := h1l.ne'
  set P1 := E1 / l with hP1def
  set P2 := E2 / (1 - l) with hP2def
  have hE1e : l * P1 = E1 := by rw [hP1def]; field_simp
  have hE2e : (1 - l) * P2 = E2 := by rw [hP2def]; field_simp
  have hfeas : tsFeasible P l P1 P2 :=
    ⟨hlI, by positivity, by positivity, by rw [hE1e, hE2e]; exact hsum⟩
  have hval : tsVal a b l P1 P2 = Jfun a b (l, E1, E2) / (2 * Real.log 2) := by
    rw [tsVal_eq_Jfun ha hb hlI, hE1e, hE2e]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgreat : IsGreatest (tsSet P a b) (tsVal a b l P1 P2) := by
    refine ⟨⟨l, P1, P2, hfeas, rfl⟩, ?_⟩
    rintro x ⟨l', P1', P2', ⟨hl', hP1', hP2', hpow⟩, rfl⟩
    have h1l' : 0 < 1 - l' := by linarith [hl'.2]
    have hmem : (l', l' * P1', (1 - l') * P2') ∈ simplexS P := by
      refine ⟨⟨⟨hl'.1.le, hl'.2.le⟩, ⟨by nlinarith [hl'.1], ?_⟩, ⟨by nlinarith, ?_⟩⟩, ?_⟩
      · nlinarith [mul_nonneg h1l'.le hP2']
      · nlinarith [mul_nonneg hl'.1.le hP1']
      · exact hpow
    rw [tsVal_eq_Jfun ha hb hl', hval]
    exact div_le_div_of_nonneg_right (hzmax hmem) (by positivity)
  have hRts : Rts P a b = tsVal a b l P1 P2 := hgreat.csSup_eq
  refine ⟨l, P1, P2, hlI, by positivity, by positivity, hfeas, hgreat, hRts, ?_⟩
  rw [hRts, hval]
  positivity

/-- Proposition `prop:ts`, strict gain: `R_BC-DPC > R_TS` whenever `σ₁² < σ₂²`. -/
theorem Rbcdpc_gt_Rts (hP : 0 < P) (ha : 0 < a) (hab : a < b) :
    Rts P a b < Rbcdpc P a b := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨l, P1, P2, ⟨hl0, hl1⟩, hP1, hP2, ⟨_, _, _, hpow⟩, _, hRts, _⟩ := Rts_attained hP ha hb
  have h1l : 0 < 1 - l := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A := 1 + P1 / a with hA
  set B := 1 + P2 / b with hB
  have hA1 : 1 < A := by have : 0 < P1 / a := by positivity
                         linarith
  have hB1 : 1 < B := by have : 0 < P2 / b := by positivity
                         linarith
  -- `L` = time-sharing value in nats, times 2
  set L := min (l * Real.log A) ((1 - l) * Real.log B) with hL
  have hval : tsVal a b l P1 P2 = L / (2 * Real.log 2) := by
    unfold tsVal
    simp only [Real.logb]
    rw [← hA, ← hB, hL, ← min_div_div_right (by positivity)]
    congr 1 <;> ring
  have hLA : L ≤ l * Real.log A := min_le_left _ _
  have hLB : L ≤ (1 - l) * Real.log B := min_le_right _ _
  -- weighted AM-GM (concavity of `log`)
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (mem_Ioi.2 (by linarith : (0 : ℝ) < A))
    (mem_Ioi.2 (by linarith : (0 : ℝ) < B)) hl0.le h1l.le (by ring)
  simp only [smul_eq_mul] at hconc
  have hX2 : Real.exp (2 * L) ≤ l * A + (1 - l) * B := by
    rw [← Real.exp_log (show 0 < l * A + (1 - l) * B by nlinarith)]
    apply Real.exp_le_exp.2; linarith
  have hsconc := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 (by linarith : (0 : ℝ) < B))
    (mem_Ioi.2 (zero_lt_one' ℝ)) (ne_of_gt hB1) h1l hl0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at hsconc
  have hX1 : Real.exp L < (1 - l) * B + l := by
    rw [← Real.exp_log (show 0 < (1 - l) * B + l by nlinarith)]
    apply Real.exp_lt_exp.2; linarith
  set X := Real.exp L with hXdef
  have hXpos : 0 < X := Real.exp_pos L
  have hXsq : Real.exp (2 * L) = X ^ 2 := by rw [hXdef, ← Real.exp_nat_mul]; norm_num
  rw [hXsq] at hX2
  -- the energy identity
  have hid : l * P1 + (1 - l) * P2 + b = a * (l * A + (1 - l) * B) + (b - a) * ((1 - l) * B + l) := by
    rw [hA, hB]; field_simp; ring
  have hmain : a * X ^ 2 + (b - a) * X < P + b := by
    have : (b - a) * X < (b - a) * ((1 - l) * B + l) := mul_lt_mul_of_pos_left hX1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hX2 ha.le]
  -- compare with the root `u*`
  set u := a * (X - 1) with hu
  have hus := uStar_eq hP ha hb
  have hlt : (u + a) * (u + b) < (uStar P a b + a) * (uStar P a b + b) := by
    rw [hus, hu]; nlinarith [hmain]
  have huu : u < uStar P a b := by
    by_contra hcon
    push_neg at hcon
    have h1 : 0 < uStar P a b + a := by linarith [(uStar_mem hP ha hb).1]
    have h2 : 0 < uStar P a b + b := by linarith [(uStar_mem hP ha hb).1]
    have := mul_le_mul (by linarith : uStar P a b + a ≤ u + a) (by linarith : uStar P a b + b ≤ u + b)
      h2.le (by linarith)
    linarith
  have hXlt : X < 1 + uStar P a b / a := by
    rw [hu] at huu
    have : X - 1 < uStar P a b / a := by rw [lt_div_iff₀ ha]; linarith
    linarith
  have hLlt : L < Real.log (1 + uStar P a b / a) := by
    rw [← Real.log_exp L]
    exact Real.log_lt_log hXpos hXlt
  rw [hRts, hval]
  have hR : Rbcdpc P a b = Real.log (1 + uStar P a b / a) / (2 * Real.log 2) := by
    unfold Rbcdpc; rw [Real.logb]; ring
  rw [hR]
  exact div_lt_div_of_pos_right hLlt (by positivity)

end

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
