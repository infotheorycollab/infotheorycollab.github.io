import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.Explicit

/-!
# Asymptotic consequences: Theorem 3 (asymptotic form), Corollary 1, Theorem 4
-/

namespace InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

open Real Set Filter Topology Finset

/-! ### Asymptotics of `U` -/

/-- `g_k(d) = (d/(d-k))² (1 + 1/((d-k) ln d))`. -/
noncomputable def gfac (k d : ℕ) : ℝ :=
  ((d : ℝ) / ((d : ℝ) - k)) ^ 2 * (1 + 1 / (((d : ℝ) - k) * Real.log d))

lemma Ubound_shift_le {d k : ℕ} (hk : 1 ≤ k) (hd : k + 2 ≤ d) :
    Ubound (d - k + 1) ≤ 4 / exp 1 * (logb 2 d / (d : ℝ) ^ 2) * gfac k d := by
  unfold Ubound gfac
  have hcast : (((d - k + 1 : ℕ) : ℝ) - 1) = (d : ℝ) - k := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  have hdk : ((k + 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
  push_cast at hdk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set ν : ℝ := (d : ℝ) - k with hν
  have hν2 : 2 ≤ ν := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hlogd : 0 < Real.log d := Real.log_pos (by linarith)
  have hl := log_two_pos'
  have hlogν : logb 2 ν ≤ logb 2 d := logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hR : 4 / exp 1 * (logb 2 d / (d : ℝ) ^ 2) * (((d : ℝ) / ν) ^ 2 * (1 + 1 / (ν * Real.log d))) =
      4 / (exp 1 * ν ^ 2) * (logb 2 d + 1 / (ν * Real.log 2)) := by
    unfold logb; field_simp
  rw [hR]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

lemma tendsto_sub_const (k : ℕ) : Tendsto (fun d : ℕ => (d : ℝ) - k) atTop atTop := by
  simpa [sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-(k : ℝ)) tendsto_natCast_atTop_atTop

lemma tendsto_div_sub (k : ℕ) : Tendsto (fun d : ℕ => (d : ℝ) / ((d : ℝ) - k)) atTop (𝓝 1) := by
  have : Tendsto (fun d : ℕ => 1 + (k : ℝ) / ((d : ℝ) - k)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_sub_const k))
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop k] with d hd
  have : (k : ℝ) < d := by exact_mod_cast hd
  have h0 : (d : ℝ) - k ≠ 0 := by linarith
  field_simp; ring

lemma tendsto_gfac (k : ℕ) : Tendsto (gfac k) atTop (𝓝 1) := by
  have hlog : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB : Tendsto (fun d : ℕ => 1 / (((d : ℝ) - k) * Real.log d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_sub_const k).atTop_mul_atTop₀ hlog)
  have h2 : Tendsto (fun d : ℕ => 1 + 1 / (((d : ℝ) - k) * Real.log d)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hB
  have := ((tendsto_div_sub k).pow 2).mul h2
  rw [one_pow, add_zero, mul_one] at this
  exact this

lemma eventually_Ubound_shift_le {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, Ubound (d - k + 1) ≤ (4 / exp 1 + η) * (logb 2 d / (d : ℝ) ^ 2) := by
  have he := exp_pos 1
  have hpos : 0 < η * exp 1 / 4 := by positivity
  have hev := (tendsto_order.1 (tendsto_gfac k)).2 (1 + η * exp 1 / 4) (by linarith)
  filter_upwards [hev, eventually_ge_atTop (k + 2)] with d hg hd
  refine (Ubound_shift_le hk hd).trans ?_
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hL : 0 ≤ logb 2 d / (d : ℝ) ^ 2 := div_nonneg (logb_nonneg (by norm_num) hd1) (by positivity)
  calc 4 / exp 1 * (logb 2 d / (d : ℝ) ^ 2) * gfac k d
      ≤ 4 / exp 1 * (logb 2 d / (d : ℝ) ^ 2) * (1 + η * exp 1 / 4) :=
        mul_le_mul_of_nonneg_left hg.le (by positivity)
    _ = (4 / exp 1 + η) * (logb 2 d / (d : ℝ) ^ 2) := by field_simp

/-- **Theorem 3 (asymptotic form).** For every `η > 0`, eventually in `d`,
`R(d) ≤ Φ_d^* ≤ (4/e + η) log₂ d / d²`. -/
theorem eventually_PhiStar_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, rate d ≤ PhiStar d ∧ PhiStar d ≤ (4 / exp 1 + η) * (logb 2 d / (d : ℝ) ^ 2) := by
  filter_upwards [eventually_Ubound_shift_le le_rfl hη, eventually_ge_atTop 3] with d h hd
  rw [show d - 1 + 1 = d by omega] at h
  exact ⟨rate_le_PhiStar (by omega), (PhiStar_le_Ubound hd).trans h⟩

/-! ### Corollary 1 -/

/-- **Corollary 1 (test count).** For `d ≥ 3` and `ε > 0` there is `T₀` such that every
`N × T` `d`-disjunct matrix with `T ≥ T₀` has `log₂ T ≤ (U(d) + ε) N`. -/
theorem test_count {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ T0 : ℕ, ∀ (N T : ℕ) (c : Fin T → Finset (Fin N)), IsDisjunctMat d c → T0 ≤ T →
      logb 2 T ≤ (Ubound d + ε) * N := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (eventually_rate_le (d := d) (by omega) hε)
  refine ⟨max (d + 1) (2 ^ (max N0 1) + 1), ?_⟩
  intro N T c hc hT
  have hTd : d < T := by have := le_max_left (d + 1) (2 ^ (max N0 1) + 1); omega
  have hT2' : 2 ^ (max N0 1) + 1 ≤ T := (le_max_right _ _).trans hT
  have hinj := hc.injective (by omega) hTd
  have hT2 : T ≤ 2 ^ N := by
    have := Fintype.card_le_of_injective c hinj
    simpa [Fintype.card_finset] using this
  have hN : max N0 1 < N := by
    by_contra h
    push_neg at h
    have : 2 ^ N ≤ 2 ^ (max N0 1) := Nat.pow_le_pow_right (by norm_num) h
    omega
  have hTmax : T ≤ Tmax N d :=
    le_csSup (Tmax_set_bdd (N := N) (by omega))
      (show T ∈ {T | ∃ c : Fin T → Finset (Fin N), IsDisjunctMat d c} from ⟨c, hc⟩)
  have h1 := hN0 N (by omega)
  have hN1 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_le_iff₀ hN1] at h1
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  calc logb 2 T ≤ logb 2 (Tmax N d) :=
        logb_le_logb_of_le (by norm_num) hT0 (by exact_mod_cast hTmax)
    _ ≤ (PhiStar d + ε) * N := h1
    _ ≤ (Ubound d + ε) * N :=
        mul_le_mul_of_nonneg_right (by linarith [PhiStar_le_Ubound hd]) hN1.le

/-- **Corollary 1 (asymptotic test count).** For every `η > 0`, for all large `d` there is `T₀`
such that every `N × T` `d`-disjunct matrix with `T ≥ T₀` satisfies
`log₂ T ≤ (4/e + η) (log₂ d / d²) N`, i.e. `N ≥ (e/4 - o(1)) (d² / log₂ d) log₂ T`. -/
theorem test_count_asymp {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∃ T0 : ℕ, ∀ (N T : ℕ) (c : Fin T → Finset (Fin N)), IsDisjunctMat d c →
      T0 ≤ T → logb 2 T ≤ (4 / exp 1 + η) * (logb 2 d / (d : ℝ) ^ 2) * N := by
  filter_upwards [eventually_Ubound_shift_le le_rfl (half_pos hη), eventually_ge_atTop 3]
    with d hU hd
  rw [show d - 1 + 1 = d by omega] at hU
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hL : 0 < logb 2 d / (d : ℝ) ^ 2 :=
    div_pos (logb_pos (by norm_num) (by linarith)) (by positivity)
  obtain ⟨T0, hT0⟩ := test_count hd (mul_pos (half_pos hη) hL)
  refine ⟨T0, fun N T c hc hT => (hT0 N T c hc hT).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith

lemma logb_nat_nonneg (n : ℕ) : 0 ≤ logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h]; simp
  · exact logb_nonneg (by norm_num) (by exact_mod_cast h)

lemma logb_nat_mono {a b : ℕ} (h : a ≤ b) : logb 2 (a : ℝ) ≤ logb 2 (b : ℝ) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · rw [ha]; simpa using logb_nat_nonneg b
  · exact logb_le_logb_of_le (by norm_num) (by exact_mod_cast ha) (by exact_mod_cast h)

/-- A `d̄`-separable matrix is `(d-1)`-disjunct. -/
lemma IsBarSeparable.disjunct {N T d : ℕ} {c : Fin T → Finset (Fin N)} (hc : IsBarSeparable d c)
    (hd : 1 ≤ d) : IsDisjunctMat (d - 1) c := by
  intro j S hj hS hsub
  have h1 := hc (insert j S) S (by rw [card_insert_of_notMem hj]; omega) (by omega) (by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi | hi, hx⟩
      · subst hi; exact Finset.mem_biUnion.mp (hsub hx)
      · exact ⟨i, hi, hx⟩
    · rintro ⟨i, hi, hx⟩; exact ⟨i, Or.inr hi, hx⟩)
  exact hj (h1 ▸ Finset.mem_insert_self j S)

lemma TsepMax_le {N d : ℕ} (hd : 2 ≤ d) : TsepMax N d ≤ Tmax N (d - 1) := by
  unfold TsepMax Tmax
  have h0 : (0 : ℕ) ∈ {T | ∃ c : Fin T → Finset (Fin N), IsBarSeparable d c} :=
    ⟨fun i => i.elim0, fun S S' _ _ _ => by ext x; exact x.elim0⟩
  apply csSup_le_csSup (Tmax_set_bdd (N := N) (d := d - 1) (by omega)) ⟨0, h0⟩
  rintro T ⟨c, hc⟩
  exact ⟨c, hc.disjunct (by omega)⟩

/-- `R_{d̄-sep}(d) ≤ R(d-1)` for `d ≥ 2`. -/
theorem rateSep_le_rate {d : ℕ} (hd : 2 ≤ d) : rateSep d ≤ rate (d - 1) := by
  unfold rateSep rate
  apply limsup_le_limsup
  · exact Eventually.of_forall (fun N =>
      div_le_div_of_nonneg_right (logb_nat_mono (TsepMax_le hd)) (Nat.cast_nonneg _))
  · exact isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall (fun N => div_nonneg (logb_nat_nonneg _) (Nat.cast_nonneg _)))
  · exact isBoundedUnder_of_eventually_le (a := logb 2 ((d - 1 : ℕ) : ℝ) + 1)
      (by filter_upwards [eventually_ge_atTop 1] with N hN using rate_seq_le (by omega) hN)

/-- **Corollary 1 (separable matrices).** For `d ≥ 4`, `R_{d̄-sep}(d) ≤ R(d-1) ≤ U(d-1)`;
moreover `U(d-1) ≤ (4/e + η) log₂ d / d²` for all large `d`. -/
theorem separable_bound :
    (∀ d : ℕ, 4 ≤ d → rateSep d ≤ rate (d - 1) ∧ rate (d - 1) ≤ Ubound (d - 1)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ d : ℕ in atTop,
      Ubound (d - 1) ≤ (4 / exp 1 + η) * (logb 2 d / (d : ℝ) ^ 2) := by
  refine ⟨fun d hd => ⟨rateSep_le_rate (by omega), ?_⟩, fun η hη => ?_⟩
  · have := rate_le_Ubound (d := d - 1) (by omega)
    exact this.1.trans this.2
  · filter_upwards [eventually_Ubound_shift_le (k := 2) (by norm_num) hη,
      eventually_ge_atTop 2] with d h hd
    rwa [show d - 2 + 1 = d - 1 by omega] at h

/-! ### Theorem 4: the matching lower bound -/

/-- Unrolled lower bound on `Φ_k(p)`. -/
lemma Phi_ge_unroll : ∀ k : ℕ, 1 ≤ k → ∀ {p : ℝ}, 0 ≤ p → p < 1 → ∀ B : ℝ,
    (∀ m : ℕ, 2 ≤ m → m ≤ k → B ≤ (1 - p) ^ (k - m) * b1 m p) →
    B ≤ (1 - p) ^ (k - 1) * h2 p → B ≤ Phi k p := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro p _ _ B _ hB
    simpa [Phi_one] using hB
  | succ k hk IH =>
    intro p hp0 hp1 B hm ht
    have h1p : 0 < 1 - p := by linarith
    rw [Phi_succ hk]
    apply le_min
    · simpa using hm (k + 1) (by omega) le_rfl
    · have hIH := IH hp0 hp1 (B / (1 - p))
        (fun m hm2 hmk => by
          rw [div_le_iff₀ h1p]
          have := hm m hm2 (by omega)
          rw [show k + 1 - m = (k - m) + 1 by omega, pow_succ] at this
          calc B ≤ (1 - p) ^ (k - m) * (1 - p) * b1 m p := this
            _ = (1 - p) ^ (k - m) * b1 m p * (1 - p) := by ring)
        (by
          rw [div_le_iff₀ h1p]
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ] at ht
          calc B ≤ (1 - p) ^ (k - 1) * (1 - p) * h2 p := ht
            _ = (1 - p) ^ (k - 1) * h2 p * (1 - p) := by ring)
      rw [div_le_iff₀ h1p] at hIH
      calc B ≤ Phi k p * (1 - p) := hIH
        _ ≤ runMax (Phi k) p * (1 - p) :=
            mul_le_mul_of_nonneg_right (Phi_le_runMax k hp0 le_rfl) h1p.le
        _ = (1 - p) * runMax (Phi k) p := by ring

/-- Entropy lower bound: `b₁(m,p) ln 2 ≥ (p/m) ln(1/p) - (p/m)²`. -/
lemma b1_ge {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ((p / m) * Real.log (1 / p) - (p / m) ^ 2) / Real.log 2 ≤ b1 m p := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set u : ℝ := p / m with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one hm0]; linarith
  set v : ℝ := 1 / m with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v < 1 := by rw [hv, div_lt_one hm0]; linarith
  have hE1 : binEntropy u = u * (Real.log m - Real.log p) - (1 - u) * Real.log (1 - u) := by
    rw [binEntropy, Real.log_inv (1 - u), Real.log_inv, hu, Real.log_div hp0.ne' hm0.ne']; ring
  have hE2 : binEntropy v = v * Real.log m - (1 - v) * Real.log (1 - v) := by
    rw [binEntropy, Real.log_inv (1 - v), Real.log_inv, hv, one_div, Real.log_inv]; ring
  have hA : (1 - u) * u ≤ -(1 - u) * Real.log (1 - u) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - u by linarith)
    nlinarith
  have hB : -(1 - v) * Real.log (1 - v) ≤ v := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - v by linarith)
    have h' : (1 - v) * (1 - (1 - v)⁻¹) = -v := by
      field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - v by linarith)]
  have hpv : p * v = u := by rw [hu, hv]; ring
  unfold b1 h2
  rw [← hu, show (1 : ℝ) / m = v from rfl, hE1, hE2]
  have hl := log_two_pos'
  rw [div_le_iff₀ hl, sub_mul, div_mul_cancel₀ _ hl.ne', mul_assoc, div_mul_cancel₀ _ hl.ne']
  rw [one_div, Real.log_inv]
  have : p * (v * Real.log m - (1 - v) * Real.log (1 - v)) ≤ u * Real.log m + u := by
    have h1 := mul_le_mul_of_nonneg_left hB hp0.le
    have e : p * (v * Real.log m - (1 - v) * Real.log (1 - v)) =
        (p * v) * Real.log m + p * (-(1 - v) * Real.log (1 - v)) := by ring
    rw [e, hpv]; linarith
  nlinarith

/-- The explicit lower-bound sequence `B_d = 4 e^{-1-4/(d-2)} (log₂ d - 3) / ((d-2) d)`. -/
noncomputable def Blow (d : ℕ) : ℝ :=
  4 * exp (-1 - 4 / ((d : ℝ) - 2)) * (logb 2 d - 3) / (((d : ℝ) - 2) * d)

lemma one_sub_two_div_ge {d : ℕ} (hd : 3 ≤ d) :
    exp (-(2 / ((d : ℝ) - 2))) ≤ 1 - 2 / d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < 1 - 2 / (d : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have e : 1 - (1 - 2 / (d : ℝ))⁻¹ = -(2 / ((d : ℝ) - 2)) := by
    have : (d : ℝ) - 2 ≠ 0 := by linarith
    field_simp; ring
  rw [e] at h
  calc exp (-(2 / ((d : ℝ) - 2))) ≤ exp (Real.log (1 - 2 / d)) := exp_le_exp.mpr h
    _ = 1 - 2 / d := exp_log hpos

lemma pow_one_sub_two_div_ge {d : ℕ} (hd : 3 ≤ d) (j : ℕ) :
    exp (-(2 * j / ((d : ℝ) - 2))) ≤ (1 - 2 / d) ^ j := by
  have h := one_sub_two_div_ge hd
  calc exp (-(2 * j / ((d : ℝ) - 2))) = exp (-(2 / ((d : ℝ) - 2))) ^ j := by
        rw [← exp_nat_mul]; congr 1; ring
    _ ≤ (1 - 2 / d) ^ j := pow_le_pow_left₀ (exp_pos _).le h j

/-- The non-tail terms of the unrolled bound dominate `B_d`. -/
lemma term_ge_Blow {d m : ℕ} (hd : 17 ≤ d) (hm2 : 2 ≤ m) (hmd : m ≤ d) :
    Blow d ≤ (1 - 2 / (d : ℝ)) ^ (d - m) * b1 m (2 / d) := by
  have hd17 : (17 : ℝ) ≤ d := by exact_mod_cast hd
  have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmdr : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hd0 : (0 : ℝ) < d := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set δ : ℝ := (d : ℝ) - 2 with hδ
  have hδ0 : 0 < δ := by linarith
  set L : ℝ := logb 2 d with hL
  have hL3 : 3 ≤ L := by
    rw [hL, show (3 : ℝ) = logb 2 8 by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, logb_pow, logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]; norm_num]
    exact logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  -- entropy part: `b₁(m, 2/d) ≥ (2/(dm)) (L - 3)`
  have hp0 : (0 : ℝ) < 2 / d := by positivity
  have hp1 : (2 : ℝ) / d ≤ 1 := by rw [div_le_one hd0]; linarith
  have hb := b1_ge hm2 hp0 hp1
  have hl := log_two_pos'
  have hl2 := log_two_gt_d9
  have hlogd : Real.log (1 / (2 / (d : ℝ))) = L * Real.log 2 - Real.log 2 := by
    rw [one_div_div, Real.log_div hd0.ne' (by norm_num), hL, logb, div_mul_cancel₀ _ hl.ne']
  set w : ℝ := 2 / (d : ℝ) / m with hw
  have hw0 : 0 < w := by positivity
  have hw_small : w ≤ 1 / 16 := by
    rw [hw, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hb' : w * (L - 3) ≤ b1 m (2 / d) := by
    refine le_trans ?_ hb
    rw [hlogd, le_div_iff₀ hl]
    norm_num at hl2
    nlinarith
  -- geometric part
  have hgeo := pow_one_sub_two_div_ge (by omega : 3 ≤ d) (d - m)
  have hcast : ((d - m : ℕ) : ℝ) = (d : ℝ) - m := by rw [Nat.cast_sub hmd]
  rw [hcast] at hgeo
  set y : ℝ := 2 * m / δ with hy
  have hy_exp : y ≤ exp (y - 1) := by linarith [add_one_le_exp (y - 1)]
  have hsplit : exp (-(2 * ((d : ℝ) - m) / δ)) = exp (-1 - 4 / δ) * exp (y - 1) := by
    rw [← exp_add]; congr 1; rw [hy]; field_simp; rw [hδ]; ring
  rw [hsplit] at hgeo
  set E : ℝ := exp (-1 - 4 / δ) with hE
  have hE0 : 0 < E := exp_pos _
  have hL0 : 0 ≤ L - 3 := by linarith
  -- assemble: `Blow d = 4 E (L-3)/(δ d) ≤ E·y·w·(L-3) ≤ ...`
  have hBlow : Blow d = E * y * w * (L - 3) := by
    unfold Blow; rw [← hδ, ← hE, ← hL, hy, hw]; field_simp; ring
  rw [hBlow]
  have hq0 : 0 ≤ (1 - 2 / (d : ℝ)) ^ (d - m) := pow_nonneg (by
    rw [sub_nonneg, div_le_one hd0]; linarith) _
  calc E * y * w * (L - 3) ≤ E * exp (y - 1) * w * (L - 3) := by
        apply mul_le_mul_of_nonneg_right _ hL0
        apply mul_le_mul_of_nonneg_right _ hw0.le
        exact mul_le_mul_of_nonneg_left hy_exp hE0.le
    _ = (E * exp (y - 1)) * (w * (L - 3)) := by ring
    _ ≤ (1 - 2 / (d : ℝ)) ^ (d - m) * b1 m (2 / d) :=
        mul_le_mul hgeo hb' (by positivity) hq0

/-- The tail term of the unrolled bound dominates `B_d`. -/
lemma tail_ge_Blow {d : ℕ} (hd : 17 ≤ d) :
    Blow d ≤ (1 - 2 / (d : ℝ)) ^ (d - 1) * h2 (2 / d) := by
  have hd17 : (17 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set δ : ℝ := (d : ℝ) - 2 with hδ
  have hδ0 : 0 < δ := by linarith
  set L : ℝ := logb 2 d with hL
  have hL3 : 3 ≤ L := by
    rw [hL, show (3 : ℝ) = logb 2 8 by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, logb_pow, logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]; norm_num]
    exact logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hl := log_two_pos'
  -- `h₂(2/d) ≥ (2/d)(L - 1)`
  have hq0 : (0 : ℝ) < 2 / d := by positivity
  have hq1 : (2 : ℝ) / d < 1 := by rw [div_lt_one hd0]; linarith
  have hh : 2 / (d : ℝ) * (L - 1) ≤ h2 (2 / d) := by
    unfold h2
    rw [le_div_iff₀ hl, binEntropy]
    have h1 : 0 ≤ (1 - 2 / (d : ℝ)) * Real.log (1 - 2 / d)⁻¹ :=
      mul_nonneg (by linarith) (Real.log_nonneg (by
        rw [one_le_inv₀ (by linarith)]; linarith))
    have h2' : Real.log (2 / (d : ℝ))⁻¹ = (L - 1) * Real.log 2 := by
      rw [inv_div, Real.log_div hd0.ne' (by norm_num), hL, logb, sub_mul, div_mul_cancel₀ _ hl.ne',
        one_mul]
    rw [h2']; nlinarith
  -- `(1 - 2/d)^{d-1} ≥ e^{-3}`
  have hgeo := pow_one_sub_two_div_ge (by omega : 3 ≤ d) (d - 1)
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hgeo
  have h3 : exp (-3) ≤ exp (-(2 * ((d : ℝ) - 1) / δ)) := by
    apply exp_le_exp.mpr
    rw [neg_le_neg_iff, div_le_iff₀ hδ0, hδ]; linarith
  have hgeo3 := h3.trans hgeo
  -- `B_d ≤ 4 e^{-1} (L-3)/(δ d) ≤ e^{-3} (2/d)(L-1)`
  have hE : exp (-1 - 4 / δ) ≤ exp (-1) :=
    exp_le_exp.mpr (by have : 0 ≤ 4 / δ := by positivity
                       linarith)
  have he2 : exp 2 < 7.5 := by
    have := exp_one_lt_d9
    have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [h2]; norm_num at this; nlinarith [exp_pos 1]
  have hkey : 4 * exp (-1) / δ ≤ 2 * exp (-3) := by
    rw [div_le_iff₀ hδ0]
    have : exp (-1) = exp 2 * exp (-3) := by rw [← exp_add]; norm_num
    rw [this]
    have := exp_pos (-3)
    nlinarith
  have hL0 : 0 ≤ L - 3 := by linarith
  calc Blow d = 4 * exp (-1 - 4 / δ) / δ * ((L - 3) / d) := by
        unfold Blow; rw [← hδ, ← hL]; field_simp
    _ ≤ 4 * exp (-1) / δ * ((L - 3) / d) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ hδ0.le; linarith
    _ ≤ 2 * exp (-3) * ((L - 1) / d) := by
        apply mul_le_mul hkey (div_le_div_of_nonneg_right (by linarith) hd0.le) (by positivity)
          (by positivity)
    _ = exp (-3) * (2 / d * (L - 1)) := by ring
    _ ≤ (1 - 2 / (d : ℝ)) ^ (d - 1) * h2 (2 / d) :=
        mul_le_mul hgeo3 hh (by nlinarith) (pow_nonneg (by linarith) _)

lemma two_div_mem {d : ℕ} (hd : 17 ≤ d) : (2 : ℝ) / d ∈ Set.Icc (0 : ℝ) 1 := by
  have hd17 : (17 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩

/-- **Explicit lower bound at `p = 2/d`.** For every `d ≥ 17`,
`Φ_d(2/d) ≥ 4 e^{-1-4/(d-2)} (log₂ d - 3) / ((d-2) d)`. -/
theorem Blow_le_Phi {d : ℕ} (hd : 17 ≤ d) : Blow d ≤ Phi d (2 / d) := by
  have hd17 : (17 : ℝ) ≤ d := by exact_mod_cast hd
  exact Phi_ge_unroll d (by omega) (two_div_mem hd).1 (by rw [div_lt_one (by linarith)]; linarith) _
    (fun m hm2 hmd => term_ge_Blow hd hm2 hmd) (tail_ge_Blow hd)

/-- **Explicit lower bound.** For every `d ≥ 17`,
`Φ_d^* ≥ 4 e^{-1-4/(d-2)} (log₂ d - 3) / ((d-2) d)`. -/
theorem Blow_le_PhiStar {d : ℕ} (hd : 17 ≤ d) : Blow d ≤ PhiStar d :=
  (Blow_le_Phi hd).trans (Phi_le_PhiStar d (two_div_mem hd))

/-- **Theorem 4.** `lim_{d → ∞} (d² / log₂ d) Φ_d^* = 4/e`. -/
theorem sharpness :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 / logb 2 d * PhiStar d) atTop (𝓝 (4 / exp 1)) := by
  have hlogb : Tendsto (fun d : ℕ => logb 2 (d : ℝ)) atTop atTop :=
    (tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  -- lower envelope
  have hlow : Tendsto (fun d : ℕ => 4 * exp (-1 - 4 / ((d : ℝ) - 2)) * ((d : ℝ) / ((d : ℝ) - 2)) *
      (1 - 3 / logb 2 d)) atTop (𝓝 (4 / exp 1)) := by
    have h1 : Tendsto (fun d : ℕ => exp (-1 - 4 / ((d : ℝ) - 2))) atTop (𝓝 (exp (-1 - 0))) :=
      (continuous_exp.tendsto _).comp
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_sub_const 2)))
    have h3 : Tendsto (fun d : ℕ => 1 - 3 / logb 2 (d : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlogb)
    have := ((h1.const_mul 4).mul (tendsto_div_sub 2)).mul h3
    convert this using 2
    rw [sub_zero, sub_zero, mul_one, mul_one, exp_neg, div_eq_mul_inv]
  -- upper envelope
  have hup : Tendsto (fun d : ℕ => 4 / exp 1 * gfac 1 d) atTop (𝓝 (4 / exp 1)) := by
    simpa using (tendsto_gfac 1).const_mul (4 / exp 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 17] with d hd
    have hd17 : (17 : ℝ) ≤ d := by exact_mod_cast hd
    have hLpos : 0 < logb 2 (d : ℝ) := logb_pos (by norm_num) (by linarith)
    have hc : 0 ≤ (d : ℝ) ^ 2 / logb 2 d := by positivity
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Blow_le_PhiStar hd) hc)
    unfold Blow
    have : (d : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  · filter_upwards [eventually_ge_atTop 3] with d hd
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hLpos : 0 < logb 2 (d : ℝ) := logb_pos (by norm_num) (by linarith)
    have hU := Ubound_shift_le (k := 1) le_rfl hd
    rw [show d - 1 + 1 = d by omega] at hU
    have h := (PhiStar_le_Ubound hd).trans hU
    have hc : 0 ≤ (d : ℝ) ^ 2 / logb 2 d := by positivity
    calc (d : ℝ) ^ 2 / logb 2 d * PhiStar d
        ≤ (d : ℝ) ^ 2 / logb 2 d * (4 / exp 1 * (logb 2 d / (d : ℝ) ^ 2) * gfac 1 d) :=
          mul_le_mul_of_nonneg_left h hc
      _ = 4 / exp 1 * gfac 1 d := by field_simp

end InfoTheory.PaperProofs.CoverFreeFamilyRateBounds
