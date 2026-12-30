import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.SingleUserStochastic
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.StrictDegradation
import Mathlib.Topology.Order.Monotone

/-! ## The finite right-hand small-key slope for physically degraded binary channels -/

open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

/-- Scaling a feasible profile down shows that the positive-budget capacity divided by
its budget is antitone. -/
private lemma stochastic_budget_ratio_antitone {Y Z : Type*} [Fintype Y] [Fintype Z]
    (WY : DMC Bool Y) (WZ : DMC Bool Z) (hs : SingleUserStanding WY WZ false)
    {δ : ℝ} (hδ : 0 < δ) :
    AntitoneOn (fun k => Lstoch WY WZ false δ k / k) (Set.Ioi 0) := by
  intro k hk l hl hkl
  change 0 < k at hk
  change 0 < l at hl
  change Lstoch WY WZ false δ l / l ≤ Lstoch WY WZ false δ k / k
  rw [theorem3_exact WY WZ false hs hδ hk.le (Or.inl hk),
    theorem3_exact WY WZ false hs hδ hl.le (Or.inl hl)]
  let a : ℝ := k / l
  have ha : 0 < a := div_pos hk hl
  have ha1 : a ≤ 1 := (div_le_one₀ hl).mpr hkl
  have hal : a * l = k := div_mul_cancel₀ _ hl.ne'
  have hScale : Lsl WY WZ false l ≤ Lsl WY WZ false k / a := by
    apply csSup_le
    · refine ⟨0, [], ?_, ?_, ?_⟩
      · rw [bVec_nil, GForm_zero]
        norm_num
      · simpa [BFunc] using hl.le
      · simp [BFunc]
    · rintro v ⟨π, hG, hBudget, rfl⟩
      have hScaledG : GForm WZ false (bVec (scaleProfile a ha.le π)) ≤ 2 := by
        rw [bVec_scale, GForm_smul]
        have hSq : a ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
        calc
          a ^ 2 * GForm WZ false (bVec π) ≤ 1 * GForm WZ false (bVec π) :=
            mul_le_mul_of_nonneg_right hSq (GForm_nonneg _ _ _)
          _ ≤ 2 := by simpa using hG
      have hScaledBudget :
          BFunc WZ false (scaleProfile a ha.le π) ≤ BFunc WY false (scaleProfile a ha.le π) + k := by
        rw [BFunc_scale, BFunc_scale]
        have h := mul_le_mul_of_nonneg_left hBudget ha.le
        rwa [mul_add, hal] at h
      have hFeasible : a * BFunc WY false π ≤ Lsl WY WZ false k := by
        apply le_csSup (Lsl_bddAbove WY WZ false hs k)
        exact ⟨scaleProfile a ha.le π, hScaledG, hScaledBudget,
          (BFunc_scale WY false a ha.le π).symm⟩
      exact (le_div_iff₀' ha).mpr hFeasible
  apply (div_le_div_iff₀ hl hk).mpr
  have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ ha).mp hScale) hl.le
  calc
    Lsl WY WZ false l * k = (Lsl WY WZ false l * a) * l := by rw [mul_assoc, hal]
    _ ≤ Lsl WY WZ false k * l := h

/-- A uniform pointwise bound for the ratio of receiver divergence to the excess warden
divergence. The quadratic Taylor terms control a neighborhood of zero, and continuity
and strict data processing control the compact interval away from zero. -/
private lemma degraded_binary_uniform_budget_ratio {Y Z : Type*} [Fintype Y] [Fintype Z]
    (WY : DMC Bool Y) (WZ : DMC Bool Z) (hs : SingleUserStanding WY WZ false)
    (hdeg : StochDegraded WZ WY) (hd : dFunc WY false true < dFunc WZ false true) :
    ∃ M ≥ 0, ∀ (p : ProbDist Bool),
      divFunc WY false p ≤ M * (divFunc WZ false p - divFunc WY false p) := by
  obtain ⟨hChi, hStrict⟩ := strict_degraded_binary_divergences WY WZ hdeg hs.warden_absCont hd
  let χY := chi2 (dmcRow WY true) (dmcRow WY false)
  let χZ := chi2 (dmcRow WZ true) (dmcRow WZ false)
  let gap : ℝ := χZ - χY
  have hGap : 0 < gap := sub_pos.mpr hChi
  obtain ⟨CY, hCY, hTaylorY⟩ := binary_divFunc_taylor WY hs.user_absCont
  obtain ⟨CZ, hCZ, hTaylorZ⟩ := binary_divFunc_taylor WZ hs.warden_absCont
  let C := CY + CZ
  have hC : 0 < C := add_pos hCY hCZ
  let η : ℝ := min 1 (min (1 / (2 * C)) (gap / (4 * C)))
  have hη : 0 < η := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  let r : ProbDist (Active Bool false) := pointMass ⟨true, by decide⟩
  have hBern (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
      activeMix false t ht₀ ht₁ r = ProbDist.bernoulli t ht₀ ht₁ := by
    apply probDist_ext
    intro b
    cases b <;> simp [activeMix, mixDist, embedActive, r, pointMass, ProbDist.bernoulli]
  have hMassLeOne (p : ProbDist Bool) : p.pmf true ≤ 1 := by
    have hSum := p.sum_one
    rw [Fintype.sum_bool] at hSum
    linarith [p.nonneg false]
  have hpBern (p : ProbDist Bool) :
      p = ProbDist.bernoulli (p.pmf true) (p.nonneg true) (hMassLeOne p) := by
    have hSum := p.sum_one
    rw [Fintype.sum_bool] at hSum
    apply probDist_ext
    intro b
    cases b <;> simp [ProbDist.bernoulli] <;> linarith
  let ratioY := fun t : Set.Icc (0 : ℝ) 1 => divRatio WY false t t.2.1 t.2.2 r
  let ratioZ := fun t : Set.Icc (0 : ℝ) 1 => divRatio WZ false t t.2.1 t.2.2 r
  let rSimplex : Simplex (Active Bool false) := ⟨r.pmf, r.nonneg, r.sum_one⟩
  have hCYRatio : Continuous ratioY :=
    (lemma2_divRatio_continuous WY false hs.user_absCont).comp
      (continuous_id.prodMk (continuous_const (y := rSimplex)))
  have hCZRatio : Continuous ratioZ :=
    (lemma2_divRatio_continuous WZ false hs.warden_absCont).comp
      (continuous_id.prodMk (continuous_const (y := rSimplex)))
  let tail : Set (Set.Icc (0 : ℝ) 1) := {t | η ≤ t.val}
  have hTailCompact : IsCompact tail :=
    (isClosed_le continuous_const continuous_subtype_val).isCompact
  have hTailNonempty : tail.Nonempty := ⟨⟨1, by norm_num, le_rfl⟩, hη1⟩
  obtain ⟨tm, htm, hMin⟩ := hTailCompact.exists_isMinOn hTailNonempty
    (hCZRatio.sub hCYRatio).continuousOn
  have hTailPos (t : Set.Icc (0 : ℝ) 1) (ht : t ∈ tail) : 0 < ratioZ t - ratioY t := by
    have htpos := hη.trans_le ht
    have h := hStrict (activeMix false t t.2.1 t.2.2 r)
      (by rw [hBern]; exact htpos)
    apply sub_pos.mpr
    simp only [ratioZ, ratioY, divRatio, if_neg htpos.ne']
    exact div_lt_div_of_pos_right h htpos
  let m : ℝ := ratioZ tm - ratioY tm
  have hm : 0 < m := hTailPos tm htm
  obtain ⟨D, hD, hUpper⟩ := lemma2_divRatio_uniform_bound WY false hs.user_absCont
  let N : ℝ := χY / 2 + C
  have hχY : 0 ≤ χY := by
    unfold χY chi2
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) ((dmcRow WY false).nonneg y)
  have hN : 0 < N := add_pos_of_nonneg_of_pos (by positivity) hC
  let M : ℝ := max (4 * N / gap) (D / m)
  have hM : 0 ≤ M := (div_nonneg (by positivity) hGap.le).trans (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  intro p
  let t := p.pmf true
  have ht0 : 0 ≤ t := p.nonneg true
  have ht1 : t ≤ 1 := hMassLeOne p
  have hp : p = ProbDist.bernoulli t ht0 ht1 := hpBern p
  by_cases ht : t = 0
  · have hp0 : p = pointMass false := by
      rw [hp]
      apply probDist_ext
      intro b
      cases b <;> simp [ProbDist.bernoulli, pointMass, ht]
    simp [hp0, divFunc, outDist_pointMass, klNats_self]
  have htpos := lt_of_le_of_ne ht0 (Ne.symm ht)
  by_cases hNear : t ≤ η
  · have htC : t * C ≤ 1 / 2 := by
      have ht' : t ≤ 1 / (2 * C) := hNear.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity : 0 < 2 * C)] at ht'
      linarith
    have htGap : t * C ≤ gap / 4 := by
      have ht' : t ≤ gap / (4 * C) := hNear.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity : 0 < 4 * C)] at ht'
      linarith
    have htCY : t * CY ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) ht0).trans htC
    have htCZ : t * CZ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) ht0).trans htC
    have hY : |divFunc WY false (ProbDist.bernoulli t ht0 ht1) - t ^ 2 / 2 * χY| ≤ t ^ 3 * CY :=
      hTaylorY t ht0 ht1 htCY
    have hZ : |divFunc WZ false (ProbDist.bernoulli t ht0 ht1) - t ^ 2 / 2 * χZ| ≤ t ^ 3 * CZ :=
      hTaylorZ t ht0 ht1 htCZ
    have hDiff : t ^ 2 * (gap / 4) ≤ divFunc WZ false p - divFunc WY false p := by
      rw [hp]
      have hSmall := mul_le_mul_of_nonneg_right htGap (sq_nonneg t)
      dsimp only [C, gap] at hSmall ⊢
      nlinarith [(abs_le.mp hY).2, (abs_le.mp hZ).1]
    have hBound : divFunc WY false p ≤ t ^ 2 * N := by
      rw [hp]
      have htCY' : t * CY ≤ C := (mul_le_mul_of_nonneg_right ht1 hCY.le).trans (by dsimp [C]; linarith)
      have := mul_le_mul_of_nonneg_right htCY' (sq_nonneg t)
      dsimp only [N]
      nlinarith [(abs_le.mp hY).2]
    calc
      divFunc WY false p ≤ t ^ 2 * N := hBound
      _ = (4 * N / gap) * (t ^ 2 * (gap / 4)) := by field_simp [hGap.ne'] <;> ring
      _ ≤ M * (t ^ 2 * (gap / 4)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ M * (divFunc WZ false p - divFunc WY false p) := mul_le_mul_of_nonneg_left hDiff hM
  · let tt : Set.Icc (0 : ℝ) 1 := ⟨t, ht0, ht1⟩
    have hMin' : m ≤ ratioZ tt - ratioY tt := hMin (le_of_not_ge hNear)
    have hUp : ratioY tt ≤ D := by
      exact (hUpper t ht0 ht1 r).2.trans (by nlinarith)
    change m ≤ divRatio WZ false t ht0 ht1 r - divRatio WY false t ht0 ht1 r at hMin'
    change divRatio WY false t ht0 ht1 r ≤ D at hUp
    simp only [divRatio, if_neg ht, hBern, ← hp] at hMin' hUp
    rw [← sub_div, le_div_iff₀ htpos] at hMin'
    rw [div_le_iff₀ htpos] at hUp
    calc
      divFunc WY false p ≤ D * t := hUp
      _ = (D / m) * (m * t) := by field_simp [hm.ne']
      _ ≤ M * (m * t) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ M * (divFunc WZ false p - divFunc WY false p) := mul_le_mul_of_nonneg_left hMin' hM

/-- The printed right-hand small-key limit for physically degraded binary channels. -/
theorem theorem3_stoch_degraded_right_limit {Y Z : Type*} [Fintype Y] [Fintype Z]
    (WY : DMC Bool Y) (WZ : DMC Bool Z) (hs : SingleUserStanding WY WZ false)
    (hdeg : StochDegraded WZ WY) (hd : dFunc WY false true < dFunc WZ false true)
    (hratio : dFunc WY false true / dFunc WZ false true <
      chi2 (dmcRow WY true) (dmcRow WY false) / chi2 (dmcRow WZ true) (dmcRow WZ false))
    {δ : ℝ} (hδ : 0 < δ) :
    let χY := chi2 (dmcRow WY true) (dmcRow WY false)
    let χZ := chi2 (dmcRow WZ true) (dmcRow WZ false)
    ∃ L : ℝ, Tendsto (fun k => Lstoch WY WZ false δ k / k) (𝓝[>] 0) (𝓝 L) ∧
      dFunc WY false true / (dFunc WZ false true - dFunc WY false true) <
        χY / (χZ - χY) ∧ χY / (χZ - χY) ≤ L := by
  intro χY χZ
  have hChi := (strict_degraded_binary_divergences WY WZ hdeg hs.warden_absCont hd).1
  obtain ⟨M, hM, hRat⟩ := degraded_binary_uniform_budget_ratio WY WZ hs hdeg hd
  have hProfile (π : Profile Bool false) :
      BFunc WY false π ≤ M * (BFunc WZ false π - BFunc WY false π) := by
    induction π with
    | nil => simp [BFunc]
    | cons e π ih =>
      have hEntry :
          divRatio WY false e.t e.t_nonneg e.t_le_one e.r ≤
            M * (divRatio WZ false e.t e.t_nonneg e.t_le_one e.r -
              divRatio WY false e.t e.t_nonneg e.t_le_one e.r) := by
        by_cases ht : e.t = 0
        · simp [divRatio, ht]
        · have htpos := lt_of_le_of_ne e.t_nonneg (Ne.symm ht)
          simp only [divRatio, if_neg ht]
          rw [← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right htpos]
          exact hRat _
      have hWeighted := mul_le_mul_of_nonneg_left hEntry e.w_nonneg
      simp only [BFunc, List.map_cons, List.sum_cons] at ih ⊢
      linarith only [hWeighted, ih]
  let F := fun k => Lstoch WY WZ false δ k / k
  have hBdd : BddAbove (F '' Set.Ioi 0) := by
    refine ⟨M, ?_⟩
    rintro v ⟨k, hk, rfl⟩
    change 0 < k at hk
    change Lstoch WY WZ false δ k / k ≤ M
    rw [theorem3_exact WY WZ false hs hδ hk.le (Or.inl hk), div_le_iff₀ hk]
    apply csSup_le
    · refine ⟨0, [], ?_, ?_, ?_⟩
      · rw [bVec_nil, GForm_zero]
        norm_num
      · simpa [BFunc] using hk.le
      · simp [BFunc]
    · rintro v ⟨π, _, hBudget, rfl⟩
      have hDiff : BFunc WZ false π - BFunc WY false π ≤ k := by linarith
      exact (hProfile π).trans (mul_le_mul_of_nonneg_left hDiff hM)
  have hLim := (stochastic_budget_ratio_antitone WY WZ hs hδ).tendsto_nhdsGT hBdd
  obtain ⟨hNear, hStrict⟩ := theorem3_stoch_degraded_slope WY WZ hs hd hChi hratio hδ
  refine ⟨_, hLim, hStrict, le_of_forall_sub_le ?_⟩
  intro ε hε
  obtain ⟨k₀, hk₀, hLower⟩ := hNear ε hε
  exact (hLower k₀ hk₀ le_rfl).trans (le_csSup hBdd ⟨k₀, hk₀, rfl⟩)

run_cmd do
  let result := ``theorem3_stoch_degraded_right_limit
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
