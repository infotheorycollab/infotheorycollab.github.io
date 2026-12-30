import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Upper
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Partition

/-! # Theorem 2 (Poisson boundary layer) and Theorem 1 (second-order term) -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

lemma BB_le {σ : Measure ℝ} (h : MemM σ) : BB ≤ FF σ := iInf_le (fun σ : {σ // MemM σ} => FF σ.1) ⟨σ, h⟩

/-! ### Uniqueness of the minimizer -/

lemma MemM.half_add {σ₁ σ₂ : Measure ℝ} (h1 : MemM σ₁) (h2 : MemM σ₂) :
    MemM (ENNReal.ofReal (1 / 2) • (σ₁ + σ₂)) := by
  obtain ⟨a0, C₁, h1⟩ := h1
  obtain ⟨b0, C₂, h2⟩ := h2
  refine ⟨by simp [a0, b0], 1 / 2 * (max C₁ 0 + max C₂ 0), fun j => ?_⟩
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
    Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  gcongr
  · exact (h1 j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · exact (h2 j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- Two minimizers of `F` over `𝓜` coincide. -/
theorem minimizer_unique {σ₁ σ₂ : Measure ℝ} (h1 : MemM σ₁) (h2 : MemM σ₂) (e1 : FF σ₁ = BB)
    (e2 : FF σ₂ = BB) (hB : BB ≠ ⊤) : σ₁ = σ₂ := by
  refine Kop_injective_MemM h1 h2 ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨s₀, hs₀⟩ := hcon
  set m := ENNReal.ofReal (1 / 2) • (σ₁ + σ₂) with hm
  have hmM : MemM m := h1.half_add h2
  have hint : ∀ f : ℝ → ℝ, Integrable f σ₁ → Integrable f σ₂ →
      ∫ x, f x ∂m = (∫ x, f x ∂σ₁ + ∫ x, f x ∂σ₂) / 2 := by
    intro f i1 i2
    rw [hm, integral_smul_measure, integral_add_measure i1 i2, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul]; ring
  have hK : ∀ s, Kop m s = (Kop σ₁ s + Kop σ₂ s) / 2 := fun s =>
    hint _ (h1.integrable_kk s) (h2.integrable_kk s)
  have f1 : FF σ₁ ≠ ⊤ := e1 ▸ hB
  have f2 : FF σ₂ ≠ ⊤ := e2 ▸ hB
  have s1 := h1.FF_ne_top_iff.1 f1
  have s2 := h2.FF_ne_top_iff.1 f2
  have hle : ∀ s, Hent (Kop m s) (dd s) ≤
      (Hent (Kop σ₁ s) (dd s) + Hent (Kop σ₂ s) (dd s)) / 2 := fun s => by
    rw [hK]; exact Hent_midpoint_le (Kop_nonneg h1.ae_nonneg s) (Kop_nonneg h2.ae_nonneg s) (dd_pos s)
  have hlt : Hent (Kop m s₀) (dd s₀) <
      (Hent (Kop σ₁ s₀) (dd s₀) + Hent (Kop σ₂ s₀) (dd s₀)) / 2 := by
    rw [hK]
    exact Hent_midpoint_lt (Kop_nonneg h1.ae_nonneg s₀) (Kop_nonneg h2.ae_nonneg s₀) (dd_pos s₀) hs₀
  have s12 : Summable fun s => (Hent (Kop σ₁ s) (dd s) + Hent (Kop σ₂ s) (dd s)) / 2 :=
    (s1.add s2).div_const 2
  have sm : Summable fun s => Hent (Kop m s) (dd s) :=
    Summable.of_nonneg_of_le hmM.Hent_nonneg hle s12
  have fm : FF m ≠ ⊤ := hmM.FF_ne_top_iff.2 sm
  have t1 := Summable.tsum_lt_tsum hle hlt sm s12
  rw [tsum_div_const, s1.tsum_add s2] at t1
  have hr := hint _ h1.integrable_rr h2.integrable_rr
  have r1 := h1.FF_toReal f1
  have r2 := h2.FF_toReal f2
  have rm := hmM.FF_toReal fm
  have hb := ENNReal.toReal_mono fm (BB_le hmM)
  rw [e1] at r1
  rw [e2] at r2
  linarith

/-! ### Bounds on `B` -/

lemma Kop_zero_eq {σ : Measure ℝ} : Kop σ 0 = ∫ x, Real.exp (-x) ∂σ := by
  unfold Kop; simp only [kk_zero]

/-- `F(ρ) = ∫ r dρ < 1`. -/
lemma FF_rho_lt_one {ρ : Measure ℝ} (hρ : MemM ρ) (hd : ∀ s, Kop ρ s = dd s) : FF ρ < 1 := by
  have h0 : FF ρ = ENNReal.ofReal (∫ x, rr x ∂ρ) := by
    unfold FF
    rw [hρ.lintegral_rr]
    simp [hd, Hent_self (dd_pos _)]
  rw [h0, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  have h1 : Kop ρ 0 = 1 := by rw [hd, dd_zero]
  have hi := hρ.integrable_kk 0
  have hne : ρ ≠ 0 := by rintro rfl; simp [Kop] at h1
  have h2 : 0 < ∫ x, (kk 0 x - rr x) ∂ρ := by
    have hpos : ∀ᵐ x ∂ρ, 0 < kk 0 x - rr x := by
      filter_upwards [hρ.ae_nonneg] with x hx
      rw [kk_zero]; linarith [rr_lt_exp hx]
    rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun x hx => hx.le)
      (hi.sub hρ.integrable_rr)]
    have : ρ (Function.support fun x => kk 0 x - rr x) = ρ univ := by
      have h := Measure.restrict_apply_univ (μ := ρ) (Function.support fun x => kk 0 x - rr x)
      rw [Measure.restrict_eq_self_of_ae_mem (hpos.mono fun x hx => hx.ne')] at h
      exact h.symm
    rw [this]; exact Measure.measure_univ_pos.2 hne
  rw [integral_sub hi hρ.integrable_rr] at h2
  unfold Kop at h1; linarith

/-- `B > 0` if `B` is attained. -/
lemma FF_pos {ρ σ : Measure ℝ} (hρ : MemM ρ) (hd : ∀ s, Kop ρ s = dd s) (hσ : MemM σ) :
    0 < FF σ := by
  rw [pos_iff_ne_zero]
  intro h0
  unfold FF at h0
  obtain ⟨a, b⟩ := add_eq_zero.1 h0
  have hK : ∀ s, Kop σ s = dd s := fun s => by
    have := ENNReal.tsum_eq_zero.1 a s
    rw [ENNReal.ofReal_eq_zero] at this
    exact (Hent_eq_zero_iff (Kop_nonneg hσ.ae_nonneg s) (dd_pos s)).1
      (le_antisymm this (hσ.Hent_nonneg s))
  rw [hσ.lintegral_rr, ENNReal.ofReal_eq_zero] at b
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hσ.ae_nonneg.mono fun x hx => rr_nonneg hx)
    hσ.integrable_rr).1 (le_antisymm b hσ.integral_rr_nonneg)
  have hx0 : ∀ᵐ x ∂σ, x = 0 := by
    filter_upwards [hz, hσ.ae_nonneg] with x h1 h2
    by_contra h3
    exact absurd h1 (rr_pos (lt_of_le_of_ne h2 (Ne.symm h3))).ne'
  have h1 : Kop σ 1 = 0 := by
    unfold Kop
    refine integral_eq_zero_of_ae (hx0.mono fun x hx => ?_)
    simp [hx, kk]
  rw [hK] at h1
  exact absurd h1 (dd_pos 1).ne'

/-! ### Theorem 2 -/

/-- **Theorem 2 (Poisson boundary layer).** The infimum `B` is attained by a unique `σ_* ∈ 𝓜`,
`0 < B < 1`, and for every sequence of capacity-achieving priors both endpoint images converge
vaguely to `σ_*`, the scaled outputs converge at both ends to `Kσ_*`, and `Z_n - e^{C_n} → 2B`. -/
theorem poisson_boundary_layer :
    0 < BB ∧ BB < 1 ∧ ∃ σs : Measure ℝ, MemM σs ∧ FF σs = BB ∧
      (∀ σ : Measure ℝ, MemM σ → FF σ = BB → σ = σs) ∧
      ∀ π : ℕ → Measure ℝ, (∀ n : ℕ, 1 ≤ n → IsCapAch n (π n)) →
        VagueTendsto (fun n => imL n (nuStar n (π n))) atTop σs ∧
        VagueTendsto (fun n => imR n (nuStar n (π n))) atTop σs ∧
        (∀ s : ℕ, Tendsto (fun n => aa n (π n) s) atTop (𝓝 (Kop σs s))) ∧
        (∀ s : ℕ, Tendsto (fun n => aa n (π n) (n - s)) atTop (𝓝 (Kop σs s))) ∧
        Tendsto (fun n => ZZ n - Real.exp (Cap n)) atTop (𝓝 (2 * BB.toReal)) := by
  -- the reference sequence and its endpoint limit
  have hex : ∀ n : ℕ, ∃ ν : Measure ℝ, 1 ≤ n → IsInput ν ∧ ∀ s ≤ n, out n ν s = vv n s := by
    intro n
    rcases Nat.lt_or_ge n 1 with h | h
    · exact ⟨0, fun h' => absurd h' (by omega)⟩
    · obtain ⟨ν, h1, h2, _⟩ := reference_measure h
      exact ⟨ν, fun _ => ⟨h1, h2⟩⟩
  choose νr hνr using hex
  have hcr : Cheap νr := fun n hn =>
    ⟨(hνr n hn).1, Fn_reference_le hn (hνr n hn).1 (hνr n hn).2⟩
  obtain ⟨ρ, hρ, hKρ, hvL, hvR⟩ := exists_rho hcr fun n hn => (hνr n hn).2
  have hB1 : BB < 1 := (BB_le hρ).trans_lt (FF_rho_lt_one hρ hKρ)
  have hBtop : BB ≠ ⊤ := (hB1.trans ENNReal.one_lt_top).ne
  -- upper bound
  have hupper : ∀ c : ℝ, 2 * BB.toReal < c → ∀ᶠ n in atTop, ZZ n - Real.exp (Cap n) ≤ c := by
    intro c hc
    have h1 : BB < ENNReal.ofReal (c / 2) := by
      rw [← ENNReal.ofReal_toReal hBtop]
      exact (ENNReal.ofReal_lt_ofReal_iff (by
        have := ENNReal.toReal_nonneg (a := BB); linarith)).2 (by linarith)
    obtain ⟨⟨σ, hσ⟩, hlt⟩ := iInf_lt_iff.1 h1
    have hF : FF σ ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
    have h2 := (cutoff hρ hKρ hσ hF).eventually (gt_mem_nhds hlt)
    obtain ⟨R, hR1, hR2⟩ := (h2.and (eventually_gt_atTop 0)).exists
    have hFR : FF (splice ρ σ R) ≠ ⊤ := (hR1.trans ENNReal.ofReal_lt_top).ne
    obtain ⟨u, hu, hle⟩ := upper_splice hcr (fun n hn => (hνr n hn).2) hρ hKρ hσ hvL hvR hR2 hFR
    have h3 : 2 * (FF (splice ρ σ R)).toReal < c := by
      have := (ENNReal.toReal_lt_toReal hFR ENNReal.ofReal_ne_top).2 hR1
      rw [ENNReal.toReal_ofReal (by
        have := ENNReal.toReal_nonneg (a := BB); linarith)] at this
      linarith
    filter_upwards [hle, hu.eventually (gt_mem_nhds h3)] with n a b using a.trans b.le
  -- subsequential limits attain `B`
  have hopt : ∀ π : ℕ → Measure ℝ, (∀ n : ℕ, 1 ≤ n → IsCapAch n (π n)) →
      Cheap fun n => nuStar n (π n) := fun π hπ n hn =>
    ⟨nuStar_isInput (hπ n hn).1, F_opt_le_two hn (hπ n hn)⟩
  have hlim : ∀ π : ℕ → Measure ℝ, (∀ n : ℕ, 1 ≤ n → IsCapAch n (π n)) →
      ∀ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop → ∀ c : ℝ,
        (∀ᶠ n in (l : Filter ℕ), ZZ n - Real.exp (Cap n) ≤ c) →
        ∃ σL σR, MemM σL ∧ MemM σR ∧
          VagueTendsto (fun n => imL n (nuStar n (π n))) l σL ∧
          VagueTendsto (fun n => imR n (nuStar n (π n))) l σR ∧
          FF σL + FF σR ≤ ENNReal.ofReal c := by
    intro π hπ l hl c hc
    have hC := hopt π hπ
    obtain ⟨σL, hL, hvσL⟩ := hC.exists_limit l hl
    obtain ⟨σR, hR, hvσR⟩ := hC.refl.exists_limit l hl
    have hvσR' : VagueTendsto (fun n => imR n (nuStar n (π n))) l σR := by
      simpa only [← imR_eq] using hvσR
    refine ⟨σL, σR, hL, hR, hvσL, hvσR', hC.lower hl hL hR hvσL hvσR' ?_⟩
    filter_upwards [hc, hl (eventually_ge_atTop 1)] with n h1 h2
    rw [Fn_nuStar h2 (hπ n h2)]; exact h1
  have hattain : ∀ π : ℕ → Measure ℝ, (∀ n : ℕ, 1 ≤ n → IsCapAch n (π n)) →
      ∀ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop →
        ∃ σL σR, MemM σL ∧ MemM σR ∧ FF σL = BB ∧ FF σR = BB ∧
          VagueTendsto (fun n => imL n (nuStar n (π n))) l σL ∧
          VagueTendsto (fun n => imR n (nuStar n (π n))) l σR := by
    intro π hπ l hl
    obtain ⟨σL, σR, hL, hR, hvσL, hvσR, _⟩ := hlim π hπ l hl _ (hl (hupper (2 * BB.toReal + 1)
      (by linarith)))
    have hsum : FF σL + FF σR ≤ 2 * BB := by
      refine le_of_forall_gt fun y hy => ?_
      rcases eq_or_ne y ⊤ with rfl | hy'
      · -- finite because of the bound at `c = 2B+1`
        obtain ⟨σL', σR', hL', hR', hv1, hv2, hb⟩ := hlim π hπ l hl _
          (hl (hupper (2 * BB.toReal + 1) (by linarith)))
        rw [hv1.unique hL'.finite hL.finite hvσL, hv2.unique hR'.finite hR.finite hvσR] at hb
        exact hb.trans_lt ENNReal.ofReal_lt_top
      · obtain ⟨z, hz1, hz2⟩ := exists_between hy
        have hz' : z ≠ ⊤ := (hz2.trans_le le_top).ne
        have hc : 2 * BB.toReal < z.toReal := by
          have := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (by norm_num) hBtop) hz').2 hz1
          simpa [ENNReal.toReal_mul] using this
        obtain ⟨σL', σR', hL', hR', hv1, hv2, hb⟩ := hlim π hπ l hl _ (hl (hupper _ hc))
        rw [hv1.unique hL'.finite hL.finite hvσL, hv2.unique hR'.finite hR.finite hvσR,
          ENNReal.ofReal_toReal hz'] at hb
        exact hb.trans_lt hz2
    have a := BB_le hL
    have b := BB_le hR
    rw [two_mul] at hsum
    refine ⟨σL, σR, hL, hR, le_antisymm ?_ a, le_antisymm ?_ b, hvσL, hvσR⟩
    · exact (ENNReal.add_le_add_iff_right hBtop).1 ((add_le_add le_rfl b).trans hsum)
    · exact (ENNReal.add_le_add_iff_left hBtop).1 ((add_le_add a le_rfl).trans hsum)
  -- fix the minimizer
  have hπ0 : ∀ n : ℕ, ∃ π : Measure ℝ, 1 ≤ n → IsCapAch n π := fun n => by
    rcases Nat.lt_or_ge n 1 with h | h
    · exact ⟨0, fun h' => absurd h' (by omega)⟩
    · obtain ⟨π, h1⟩ := exists_isCapAch h
      exact ⟨π, fun _ => h1⟩
  choose π0 hπ0 using hπ0
  obtain ⟨σs, _, hσs, _, hFs, _⟩ := hattain π0 hπ0 (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  have huniq : ∀ σ : Measure ℝ, MemM σ → FF σ = BB → σ = σs := fun σ h1 h2 =>
    minimizer_unique h1 hσs h2 hFs hBtop
  refine ⟨hFs ▸ FF_pos hρ hKρ hσs, hB1, σs, hσs, hFs, huniq, fun π hπ => ?_⟩
  have hC := hopt π hπ
  have hvL' : VagueTendsto (fun n => imL n (nuStar n (π n))) atTop σs :=
    VagueTendsto.of_ultrafilter fun l hl => by
      obtain ⟨σL, _, hL, _, e, _, hv, _⟩ := hattain π hπ l hl
      rwa [huniq σL hL e] at hv
  have hvR'' : VagueTendsto (fun n => imR n (nuStar n (π n))) atTop σs :=
    VagueTendsto.of_ultrafilter fun l hl => by
      obtain ⟨_, σR, _, hR, _, e, _, hv⟩ := hattain π hπ l hl
      rwa [huniq σR hR e] at hv
  refine ⟨hvL', hvR'', fun s => ?_, fun s => ?_, ?_⟩
  · simp only [aa_eq_out]; exact hC.tendsto_out le_rfl hσs hvL' s
  · have hv2 : VagueTendsto (fun n => imL n
        (InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder.refl (nuStar n (π n))))
        atTop σs := by simpa only [← imR_eq] using hvR''
    refine (hC.refl.tendsto_out le_rfl hσs hv2 s).congr' ?_
    filter_upwards [eventually_ge_atTop s] with n hn
    rw [out_refl n _ hn, aa_eq_out]
  · rw [tendsto_order]
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · by_contra hcon
      rw [not_eventually] at hcon
      -- an ultrafilter along which the cost stays below `c`
      have hne : (atTop ⊓ 𝓟 {n : ℕ | ¬c < ZZ n - Real.exp (Cap n)}).NeBot :=
        frequently_iff_neBot.1 hcon
      set l := Ultrafilter.of (atTop ⊓ 𝓟 {n : ℕ | ¬c < ZZ n - Real.exp (Cap n)}) with hl
      have hl1 : (l : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
      have hl2 : ∀ᶠ n in (l : Filter ℕ), ZZ n - Real.exp (Cap n) ≤ c := by
        have : {n : ℕ | ¬c < ZZ n - Real.exp (Cap n)} ∈ (l : Filter ℕ) :=
          (Ultrafilter.of_le _) (mem_inf_of_right (mem_principal_self _))
        filter_upwards [this] with n hn using not_lt.1 hn
      obtain ⟨σL, σR, hL, hR, _, _, hb⟩ := hlim π hπ l hl1 c hl2
      have h1 : BB + BB ≤ ENNReal.ofReal c := (add_le_add (BB_le hL) (BB_le hR)).trans hb
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_add hBtop hBtop] at h2
      have hBpos : 0 < BB.toReal :=
        ENNReal.toReal_pos (hFs ▸ (FF_pos hρ hKρ hσs).ne') hBtop
      rcases le_or_gt 0 c with h0 | h0
      · rw [ENNReal.toReal_ofReal h0] at h2; linarith
      · rw [ENNReal.ofReal_of_nonpos h0.le, ENNReal.toReal_zero] at h2; linarith
    · obtain ⟨c', h1, h2⟩ := exists_between hc
      exact (hupper c' h1).mono fun n hn => hn.trans_lt h2

/-! ### Theorem 1 -/

/-- `e^{C_n} = √(nπ/(2e)) + 2(∑_s (d_s - q_s) - B) + o(1)`. -/
theorem exp_Cap_expansion :
    Tendsto (fun n : ℕ => Real.exp (Cap n) - √(Real.pi / (2 * Real.exp 1)) * √(n : ℝ)) atTop
      (𝓝 (2 * EE - 2 * BB.toReal)) := by
  obtain ⟨_, _, σs, _, _, _, hall⟩ := poisson_boundary_layer
  have hπ0 : ∀ n : ℕ, ∃ π : Measure ℝ, 1 ≤ n → IsCapAch n π := fun n => by
    rcases Nat.lt_or_ge n 1 with h | h
    · exact ⟨0, fun h' => absurd h' (by omega)⟩
    · obtain ⟨π, h1⟩ := exists_isCapAch h
      exact ⟨π, fun _ => h1⟩
  choose π0 hπ0 using hπ0
  obtain ⟨_, _, _, _, hZ⟩ := hall π0 hπ0
  obtain ⟨C, hC⟩ := ZZ_expansion
  have hpi := Real.pi_pos
  have hsqn : ∀ n : ℕ, √((n : ℝ) * Real.pi / (2 * Real.exp 1)) =
      √(Real.pi / (2 * Real.exp 1)) * √(n : ℝ) := fun n => by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have h1 : Tendsto (fun n : ℕ => ZZ n - √((n : ℝ) * Real.pi / (2 * Real.exp 1)) - 2 * EE)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => C / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun n hn => hC n hn) h2
  have h3 := (h1.sub hZ).add_const (2 * EE)
  rw [zero_sub, neg_add_eq_sub] at h3
  refine h3.congr fun n => ?_
  rw [hsqn]; ring

/-- **Theorem 1 (second-order term), analytic part**: with
`κ = √(8e/π)(∑_s (d_s - q_s) - B)`, `C_n = ½ ln(nπ/(2e)) + κ n^{-1/2} + o(n^{-1/2})`. -/
theorem second_order :
    Tendsto (fun n : ℕ => √(n : ℝ) *
      (Cap n - 1 / 2 * Real.log (n * Real.pi / (2 * Real.exp 1)))) atTop (𝓝 kappa) := by
  have hpi := Real.pi_pos
  set b := √(Real.pi / (2 * Real.exp 1)) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hsqn : ∀ n : ℕ, √((n : ℝ) * Real.pi / (2 * Real.exp 1)) = b * √(n : ℝ) := fun n => by
    rw [hb, ← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hw : Tendsto (fun n : ℕ => Real.exp (Cap n) - b * √(n : ℝ)) atTop
      (𝓝 (2 * EE - 2 * BB.toReal)) := exp_Cap_expansion
  -- take logarithms
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  set w : ℕ → ℝ := fun n => (Real.exp (Cap n) - b * √(n : ℝ)) / b with hwdef
  have hw2 : Tendsto w atTop (𝓝 ((2 * EE - 2 * BB.toReal) / b)) := hw.div_const b
  have hlog : Tendsto (fun n : ℕ => √(n : ℝ) * Real.log (1 + w n / √(n : ℝ))) atTop
      (𝓝 ((2 * EE - 2 * BB.toReal) / b)) := by
    have h1 : Tendsto (fun n : ℕ => w n / √(n : ℝ)) atTop (𝓝 0) := hw2.div_atTop hsq
    have hup : ∀ᶠ n : ℕ in atTop, √(n : ℝ) * Real.log (1 + w n / √(n : ℝ)) ≤ w n := by
      filter_upwards [eventually_gt_atTop 0, h1.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
        with n hn hn2
      have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + w n / √(n : ℝ))
      calc √(n : ℝ) * Real.log (1 + w n / √(n : ℝ)) ≤ √(n : ℝ) * (w n / √(n : ℝ)) := by
            gcongr; linarith
        _ = w n := mul_div_cancel₀ _ hs.ne'
    have hlow : ∀ᶠ n : ℕ in atTop, w n / (1 + w n / √(n : ℝ)) ≤
        √(n : ℝ) * Real.log (1 + w n / √(n : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0, h1.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
        with n hn hn2
      have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
      have hp : 0 < 1 + w n / √(n : ℝ) := by linarith
      have h2 := Real.one_sub_inv_le_log_of_pos hp
      calc w n / (1 + w n / √(n : ℝ)) = √(n : ℝ) * (1 - (1 + w n / √(n : ℝ))⁻¹) := by
            have : √(n : ℝ) + w n ≠ 0 := by
              have := mul_pos hs hp
              rw [mul_add, mul_one, mul_div_cancel₀ _ hs.ne'] at this
              exact this.ne'
            field_simp
            ring
        _ ≤ _ := by gcongr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ hw2 hlow hup
    have h2 := hw2.div (h1.const_add 1) (by norm_num)
    rw [add_zero, div_one] at h2
    exact h2
  have hkap : (2 * EE - 2 * BB.toReal) / b = kappa := by
    unfold kappa
    have h1 : √(8 * Real.exp 1 / Real.pi) = 2 / b := by
      rw [hb, eq_div_iff hb0.ne', ← Real.sqrt_mul (by positivity)]
      rw [show 8 * Real.exp 1 / Real.pi * (Real.pi / (2 * Real.exp 1)) = 2 ^ 2 by field_simp; ring]
      exact Real.sqrt_sq (by norm_num)
    have h2 : EE = ∑' s : ℕ, (dd s - qq s) := rfl
    rw [h1, h2]; ring
  rw [hkap] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  congr 1
  have e1 : 1 + w n / √(n : ℝ) = Real.exp (Cap n) / (b * √(n : ℝ)) := by
    simp only [hwdef]; field_simp; ring
  rw [e1, Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp, ← hsqn,
    Real.log_sqrt (by positivity)]
  ring

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
