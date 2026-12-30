import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.CitedInputs
import Mathlib.Algebra.BigOperators.Field

/-!
# Proposition 1 (Unified Burnashev Sandwich & Distance-Only Obstruction)
# and Section 2 Repeats Lemma

Formalizes:
- Proposition 1(1): `burnashev_L_eq_h2` (`L(ω) = h₂(ω)` for `0 < ω < 1/2`).
- Proposition 1(2): `unified_burnashev_sandwich` and `sandwich_width_bound`.
- Proposition 1(3): `distance_only_obstruction` and `straight_line_obstruction`.
- Section 2: `SD_mono_M` (monotonicity of `S_D(n, M, z)` in `M` via singleton mixing)
  and `repeats_normalization_ge_SD` (allowing repeated codewords never beats Delsarte LP).
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Real Finset

/-! ### Proposition 1(1): Exact Collapse `L(ω) = h₂(ω)` -/

theorem burnashev_L_eq_h2 {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    burnashevL ω = h2 ω := by
  unfold burnashevL
  set r := Real.sqrt (1 - 2 * ω) with hr_def
  have h12ω : 0 < 1 - 2 * ω := by linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h12ω
  have hr_sq : r ^ 2 = 1 - 2 * ω := Real.sq_sqrt h12ω.le
  have hr_lt1 : r < 1 := by
    have : r ^ 2 < 1 ^ 2 := by rw [hr_sq]; linarith
    nlinarith
  set t := (1 - r) / 2 with ht_def
  set s := 1 - ω with hs_def
  have ht0 : 0 < t := by rw [ht_def]; linarith
  have ht1 : t < 1 := by rw [ht_def]; linarith
  have h1t : 0 < 1 - t := by linarith
  have hs0 : 0 < s := by rw [hs_def]; linarith
  have hω_eq : ω = 2 * t * (1 - t) := by
    rw [ht_def]; nlinarith [hr_sq]
  have hs_eq : s = t ^ 2 + (1 - t) ^ 2 := by
    rw [hs_def, hω_eq]; ring
  have hnum : (2 * t - ω) / (2 * (1 - ω)) = t ^ 2 / s := by
    rw [← hs_def, hω_eq]; field_simp; ring
  have h1num : 1 - t ^ 2 / s = (1 - t) ^ 2 / s := by
    rw [hs_eq]; field_simp [hs_eq ▸ hs0.ne']; ring
  dsimp only
  have hnum' : (2 * t - ω) / (2 * s) = t ^ 2 / s := hnum
  rw [hnum', h2_eq t, h2_eq (t ^ 2 / s), h2_eq ω, h1num]
  rw [log2_div (pow_pos ht0 2).ne' hs0.ne',
      log2_div (pow_pos h1t 2).ne' hs0.ne',
      log2_pow t 2, log2_pow (1 - t) 2]
  have hlogω : log2 ω = 1 + log2 t + log2 (1 - t) := by
    rw [hω_eq, log2_mul (by positivity) h1t.ne', log2_mul two_ne_zero ht0.ne', log2_two]
  rw [hlogω]
  have h1ω : 1 - ω = s := rfl
  rw [h1ω]
  field_simp [hs0.ne']
  push_cast
  rw [hω_eq, hs_eq]
  ring

/-! ### Proposition 1(2): Unified Burnashev Sandwich & Width Bound -/

/-- Monotonicity of `δ ↦ b - log₂((1 - δ)/δ)` on `(0, 1)`. -/
lemma Gz_deriv_mono {z δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h2' : δ₂ < 1) (hle : δ₁ ≤ δ₂) :
    bParam z - log2 ((1 - δ₁) / δ₁) ≤ bParam z - log2 ((1 - δ₂) / δ₂) := by
  have h1' : δ₁ < 1 := lt_of_le_of_lt hle h2'
  have h2 : 0 < δ₂ := lt_of_lt_of_le h1 hle
  have hdiv : (1 - δ₂) / δ₂ ≤ (1 - δ₁) / δ₁ := by
    rw [div_le_div_iff₀ h2 h1]
    nlinarith
  have hlog := log2_le_log2 (by positivity : 0 < (1 - δ₂) / δ₂) hdiv
  linarith

theorem unified_burnashev_sandwich {p : ℝ} (inp : GallagerBurnashevInput p)
    {R : ℝ} (hR0 : 0 < R) (hRcrit : R ≤ RcritBSC p) (hR1 : R < 1) :
    let z := zBSC p
    let q := qParam z
    let LG := Gz z (max q (inp.dGV R)) - R
    let UB := Gz z (max q (inp.omegaR R)) - R
    LG ≤ inp.E_minus_bsc R ∧ inp.E_minus_bsc R ≤ inp.E_plus_bsc R ∧ inp.E_plus_bsc R ≤ UB := by
  intro z q LG UB
  have hz0 : 0 < z := zBSC_pos inp.hp0 (by linarith [inp.hp1])
  have h1 : LG ≤ inp.E_minus_bsc R := inp.gallager_lower R hR0 hRcrit
  have h2 : inp.E_minus_bsc R ≤ inp.E_plus_bsc R := inp.E_le R hR0 hRcrit
  have h3 : inp.E_plus_bsc R ≤ UB := by
    by_cases hR2 : R ≤ inp.R2
    · have hω_ge_q : q ≤ inp.omegaR R := (inp.omegaR_ge_q_iff R hR0 hRcrit).mpr hR2
      have hω_mem := inp.omegaR_mem R hR0 hR1
      have hL := burnashev_L_eq_h2 hω_mem.1 hω_mem.2
      have hup := inp.burnashev_upper_low R hR0 hR2
      rw [hL] at hup
      simpa [UB, Gz, max_eq_right hω_ge_q] using hup
    · push_neg at hR2
      have hω_lt_q : inp.omegaR R < q := by
        by_contra hge
        push_neg at hge
        exact not_le.mpr hR2 ((inp.omegaR_ge_q_iff R hR0 hRcrit).mp hge)
      have hup := inp.burnashev_upper_high R hR2.le hRcrit
      have hUB : UB = aParam (zBSC p) - R := by
        simp only [UB, max_eq_left hω_lt_q.le, q, z, Gz_at_q hz0]
      rw [hUB]; exact hup
  exact ⟨h1, h2, h3⟩

theorem sandwich_width_bound {p : ℝ} (inp : GallagerBurnashevInput p)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    let z := zBSC p
    let q := qParam z
    let LG := Gz z (max q (inp.dGV R)) - R
    let UB := Gz z (max q (inp.omegaR R)) - R
    0 ≤ UB - LG ∧
    UB - LG ≤ max 0 (inp.omegaR R - max q (inp.dGV R)) *
      (bParam z - log2 ((1 - inp.omegaR R) / inp.omegaR R)) := by
  intro z q LG UB
  have hz0 : 0 < z := zBSC_pos inp.hp0 (by linarith [inp.hp1])
  have hz1 : z < 1 := zBSC_lt_one inp.hp0 inp.hp1
  have hq0 : 0 < q := qParam_pos hz0
  have hq_half : q < 1 / 2 := qParam_lt_half hz0 hz1
  have hd_mem := inp.dGV_mem R hR0 hR1
  have hω_mem := inp.omegaR_mem R hR0 hR1
  have hd_le_ω : inp.dGV R ≤ inp.omegaR R := inp.omegaR_ge_dGV R hR0 hR1
  set a := max q (inp.dGV R)
  set c := max q (inp.omegaR R)
  have ha_le_c : a ≤ c := max_le_max_left q hd_le_ω
  have hq_le_a : q ≤ a := le_max_left _ _
  have hc_le_half : c ≤ 1 / 2 := max_le hq_half.le hω_mem.2.le
  have hdiff : UB - LG = Gz z c - Gz z a := by ring
  rw [hdiff]
  have hnonneg : 0 ≤ Gz z c - Gz z a := by
    rcases eq_or_lt_of_le ha_le_c with heq | hlt
    · rw [heq, sub_self]
    · exact sub_nonneg.mpr (Gz_strictMonoOn_right hz0 hz1
        ⟨hq_le_a, le_trans ha_le_c hc_le_half⟩ ⟨le_trans hq_le_a ha_le_c, hc_le_half⟩ hlt).le
  refine ⟨hnonneg, ?_⟩
  rcases eq_or_lt_of_le ha_le_c with heq | hlt
  · rw [← heq, sub_self]
    have hmax0 : 0 ≤ max 0 (inp.omegaR R - a) := le_max_left _ _
    by_cases hωq : q ≤ inp.omegaR R
    · have hder_nonneg : 0 ≤ bParam z - log2 ((1 - inp.omegaR R) / inp.omegaR R) := by
        rcases eq_or_lt_of_le hωq with hqeq | hqlt
        · rw [(Gz_deriv_eq_zero_iff hz0 hω_mem.1 (by linarith [hω_mem.2])).mpr hqeq.symm]
        · exact ((Gz_deriv_pos_iff hz0 hω_mem.1 (by linarith [hω_mem.2])).mpr hqlt).le
      exact mul_nonneg hmax0 hder_nonneg
    · push_neg at hωq
      have hsub : inp.omegaR R - a ≤ 0 := by linarith [le_max_left q (inp.dGV R)]
      rw [max_eq_left hsub, zero_mul]
  · -- Strict case `a < c`, hence `c = omegaR R > q`
    have hc_eq : c = inp.omegaR R := by
      rcases max_choice q (inp.omegaR R) with hq | hω
      · exfalso; linarith [le_max_left q (inp.dGV R)]
      · exact hω
    rw [hc_eq] at hlt ⊢
    have hmax_pos : max 0 (inp.omegaR R - a) = inp.omegaR R - a := max_eq_right (sub_nonneg.mpr hlt.le)
    rw [hmax_pos]
    have hcont : ContinuousOn (Gz z) (Set.Icc a (inp.omegaR R)) :=
      ((continuous_const.mul continuous_id).add continuous_const |>.sub
        continuous_h2).continuousOn
    have hdiff_on : ∀ x ∈ Set.Ioo a (inp.omegaR R),
        HasDerivAt (Gz z) (bParam z - log2 ((1 - x) / x)) x := by
      intro x hx
      exact hasDerivAt_Gz (lt_trans (lt_of_lt_of_le hq0 hq_le_a) hx.1)
        (lt_trans hx.2 (by linarith [hω_mem.2]))
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (Gz z)
      (fun x => bParam z - log2 ((1 - x) / x)) hlt hcont hdiff_on
    have hmvt : Gz z (inp.omegaR R) - Gz z a =
        (inp.omegaR R - a) * (bParam z - log2 ((1 - ξ) / ξ)) := by
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hξ_eq
      linarith
    rw [hmvt]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hlt.le)
    exact Gz_deriv_mono (lt_trans (lt_of_lt_of_le hq0 hq_le_a) hξ_mem.1)
      (by linarith [hω_mem.2]) hξ_mem.2.le

/-! ### Proposition 1(3): Distance-Only and Straight-Line Obstruction -/

theorem distance_only_obstruction {z R dGV δstar : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hd0 : 0 < dGV) (hd1 : dGV < 1 / 2) (hd_spec : 1 - h2 dGV = R)
    (hδstar : dGV ≤ δstar) :
    aParam z - R ≤ bParam z * dGV ∧
    bParam z * dGV ≤ bParam z * δstar ∧
    (bParam z * δstar = aParam z - R ↔ R = Rx z ∧ δstar = qParam z) := by
  have hb : 0 < bParam z := bParam_pos hz0 hz1
  have hGz_eq : Gz z dGV - R = bParam z * dGV := by
    unfold Gz; linarith
  have hineq1 : aParam z - R ≤ bParam z * dGV := by
    rw [← hGz_eq]
    linarith [Gz_ge_aParam hz0 hz1 hd0.le hd1.le]
  have hineq2 : bParam z * dGV ≤ bParam z * δstar :=
    mul_le_mul_of_nonneg_left hδstar hb.le
  refine ⟨hineq1, hineq2, ?_⟩
  constructor
  · intro heq
    have h2_eq : bParam z * dGV = bParam z * δstar := by linarith
    have hδ_eq : dGV = δstar := mul_left_cancel₀ hb.ne' h2_eq
    have h1_eq : Gz z dGV = aParam z := by linarith
    have hd_eq_q : dGV = qParam z := by
      by_contra hne
      have := Gz_gt_aParam_of_ne hz0 hz1 hd0.le hd1.le hne
      linarith
    refine ⟨?_, by linarith⟩
    unfold Rx; rw [← hd_eq_q, hd_spec]
  · rintro ⟨hR_eq, hδ_eq⟩
    have hq_mem : qParam z ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨(qParam_pos hz0).le, (qParam_lt_half hz0 hz1).le⟩
    have hd_mem : dGV ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hd0.le, hd1.le⟩
    have hh2_eq : h2 dGV = h2 (qParam z) := by
      unfold Rx at hR_eq; linarith
    have hd_eq_q : dGV = qParam z := h2_strictMonoOn.injOn hd_mem hq_mem hh2_eq
    rw [hδ_eq, ← hd_eq_q, ← hGz_eq, hd_eq_q, Gz_at_q hz0]

theorem straight_line_obstruction {z R0 Rcrit R dGV0 δstar0 : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hd0 : 0 < dGV0) (hd1 : dGV0 < 1 / 2) (hd_spec : 1 - h2 dGV0 = R0)
    (hδstar : dGV0 ≤ δstar0)
    (hR0_lt : R0 < R) (hR_lt : R < Rcrit) :
    let lam := (R - R0) / (Rcrit - R0)
    let slVal := (1 - lam) * (bParam z * δstar0) + lam * (aParam z - Rcrit)
    aParam z - R ≤ slVal ∧
    (slVal = aParam z - R ↔ R0 = Rx z ∧ δstar0 = qParam z) := by
  intro lam slVal
  have hdenom : 0 < Rcrit - R0 := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hdenom
  have hlam1 : lam < 1 := by
    rw [div_lt_one hdenom]; linarith
  have h1lam : 0 < 1 - lam := by linarith
  have hR_conv : (1 - lam) * R0 + lam * Rcrit = R := by
    simp only [lam]; field_simp [hdenom.ne']; ring
  have hobs := distance_only_obstruction hz0 hz1 hd0 hd1 hd_spec hδstar
  have hge : aParam z - R0 ≤ bParam z * δstar0 := le_trans hobs.1 hobs.2.1
  have hdiff : slVal - (aParam z - R) = (1 - lam) * (bParam z * δstar0 - (aParam z - R0)) := by
    simp only [slVal]; linarith [hR_conv]
  constructor
  · have : 0 ≤ (1 - lam) * (bParam z * δstar0 - (aParam z - R0)) :=
      mul_nonneg h1lam.le (sub_nonneg.mpr hge)
    linarith
  · constructor
    · intro heq
      have h0 : (1 - lam) * (bParam z * δstar0 - (aParam z - R0)) = 0 := by linarith
      have hsub : bParam z * δstar0 - (aParam z - R0) = 0 :=
        (mul_eq_zero.mp h0).resolve_left h1lam.ne'
      exact hobs.2.2.mp (sub_eq_zero.mp hsub)
    · intro h
      have heq := hobs.2.2.mpr h
      rw [heq, sub_self, mul_zero] at hdiff
      linarith

/-! ### Section 2: Singleton Mixing & Repeats Never Beat Delsarte LP -/

lemma krawtchoukNorm_zero (n j : ℕ) : krawtchoukNorm n j 0 = if j ≤ n then 1 else 0 := by
  unfold krawtchoukNorm krawtchouk
  have hrc0 : ∀ r : ℕ, realChoose 0 r = if r = 0 then 1 else 0 := by
    intro r
    induction r with
    | zero => simp [realChoose]
    | succ r ih =>
      simp only [realChoose, ih]
      cases r <;> simp
  have hsum : ∑ r ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ r * realChoose 0 r * realChoose ((n : ℝ) - 0) (j - r) =
      realChoose (n : ℝ) j := by
    rw [Finset.sum_eq_single 0]
    · simp [hrc0]
    · intro r _ hr0; simp [hrc0, hr0]
    · intro h; simp at h
  simp only [Nat.cast_zero]
  rw [hsum]
  have hrc_nat : ∀ (m k : ℕ), realChoose (m : ℝ) k = (Nat.choose m k : ℝ) := by
    intro m k
    induction k with
    | zero => simp [realChoose]
    | succ k ih =>
      simp only [realChoose, ih]
      have hch := Nat.choose_succ_right_eq m k
      have hcast : ((Nat.choose m (k + 1) * (k + 1) : ℕ) : ℝ) =
          ((Nat.choose m k * (m - k) : ℕ) : ℝ) := by exact_mod_cast hch
      by_cases hkm : k ≤ m
      · push_cast [Nat.cast_sub hkm] at hcast
        rw [div_eq_iff (by positivity : (k : ℝ) + 1 ≠ 0)]
        linarith
      · push_neg at hkm
        have h1 : Nat.choose m k = 0 := Nat.choose_eq_zero_of_lt hkm
        have h2 : Nat.choose m (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2]
  rw [hrc_nat]
  split_ifs with hjn
  · have hpos : (0 : ℝ) < (Nat.choose n j : ℝ) := by exact_mod_cast Nat.choose_pos hjn
    exact div_self hpos.ne'
  · have h0 : Nat.choose n j = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjn)
    simp [h0]

/-- The singleton spectrum `e₀ = (1, 0, ..., 0)` is Delsarte-feasible of mass 1. -/
lemma singleton_delsarteFeasible (n : ℕ) :
    DelsarteFeasible n 1 (fun i : Fin (n + 1) => if i = 0 then 1 else 0) where
  A0_eq_one := by simp
  nonneg := fun i => by split_ifs <;> norm_num
  mass_eq := by simp
  krawtchouk_nonneg := fun j => by
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, one_mul, Fin.val_zero, krawtchoukNorm_zero]
      split_ifs <;> norm_num
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ 0) h

/-- Mixing any Delsarte-feasible spectrum of mass `M₂` with the singleton `(1, 0, ..., 0)`
    produces a Delsarte-feasible spectrum of any mass `1 ≤ M₁ ≤ M₂` with energy scaled by
    `(M₁ - 1) / (M₂ - 1) ≤ 1`. -/
lemma delsarteFeasible_mix_singleton {n : ℕ} {M₁ M₂ : ℝ} {A : Fin (n + 1) → ℝ}
    (hA : DelsarteFeasible n M₂ A) (hM1 : 1 ≤ M₁) (hM12 : M₁ ≤ M₂) :
    ∃ A' : Fin (n + 1) → ℝ,
      DelsarteFeasible n M₁ A' ∧
      (∀ i : Fin (n + 1), 0 < i.1 → A' i ≤ A i) ∧
      (∀ z : ℝ, 0 ≤ z → delsarteEnergy z A' ≤ delsarteEnergy z A) := by
  by_cases hM2 : M₂ = 1
  · have hM1_eq : M₁ = 1 := le_antisymm (hM2 ▸ hM12) hM1
    subst hM1_eq
    exact ⟨A, hM2 ▸ hA, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  · have hM2_gt : 1 < M₂ := lt_of_le_of_ne (le_trans hM1 hM12) (Ne.symm hM2)
    set t := (M₁ - 1) / (M₂ - 1)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let e0 : Fin (n + 1) → ℝ := fun i => if i = 0 then 1 else 0
    let A' : Fin (n + 1) → ℝ := fun i => t * A i + (1 - t) * e0 i
    have he0 := singleton_delsarteFeasible n
    have hA' : DelsarteFeasible n M₁ A' := {
      A0_eq_one := by simp [A', e0, hA.A0_eq_one]
      nonneg := fun i => add_nonneg (mul_nonneg ht0 (hA.nonneg i))
        (mul_nonneg (by linarith) (he0.nonneg i))
      mass_eq := by
        have he0_sum : ∑ i : Fin (n + 1), e0 i = 1 := he0.mass_eq
        simp only [A', Finset.sum_add_distrib, ← Finset.mul_sum, hA.mass_eq, he0_sum, mul_one]
        simp only [t]; field_simp [(by linarith : M₂ - 1 ≠ 0)]; ring
      krawtchouk_nonneg := fun j => by
        have : ∑ i : Fin (n + 1), A' i * krawtchoukNorm n j.1 i.1 =
            t * (∑ i, A i * krawtchoukNorm n j.1 i.1) +
            (1 - t) * (∑ i, e0 i * krawtchoukNorm n j.1 i.1) := by
          simp only [A', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [this]
        exact add_nonneg (mul_nonneg ht0 (hA.krawtchouk_nonneg j))
          (mul_nonneg (by linarith) (he0.krawtchouk_nonneg j))
    }
    have hle : ∀ i : Fin (n + 1), 0 < i.1 → A' i ≤ A i := by
      intro i hi
      have hi0 : i ≠ 0 := by intro h; subst h; simp at hi
      simp only [A', e0, hi0, ↓reduceIte, mul_zero, add_zero]
      exact mul_le_of_le_one_left (hA.nonneg i) ht1
    refine ⟨A', hA', hle, ?_⟩
    intro z hz
    unfold delsarteEnergy
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_filter] at hi
    exact mul_le_mul_of_nonneg_right (hle i hi.2) (pow_nonneg hz _)

/-- `S_D(n, M, z)` is nondecreasing in `M ≥ 1` for `z ≥ 0` (whenever mass `M₂` is feasible). -/
theorem SD_mono_M {n : ℕ} {M₁ M₂ z : ℝ} (hz : 0 ≤ z) (hM1 : 1 ≤ M₁) (hM12 : M₁ ≤ M₂)
    (hfeas : ∃ A : Fin (n + 1) → ℝ, DelsarteFeasible n M₂ A) :
    SD n M₁ z ≤ SD n M₂ z := by
  unfold SD
  obtain ⟨A₀, hA₀⟩ := hfeas
  have hne : { e : ℝ | ∃ A : Fin (n + 1) → ℝ,
      DelsarteFeasible n M₂ A ∧ e = delsarteEnergy z A }.Nonempty := ⟨_, A₀, hA₀, rfl⟩
  apply le_csInf hne
  rintro e ⟨A, hA, rfl⟩
  obtain ⟨A', hA', _, he⟩ := delsarteFeasible_mix_singleton hA hM1 hM12
  have hbdd : BddBelow { e : ℝ | ∃ A : Fin (n + 1) → ℝ,
      DelsarteFeasible n M₁ A ∧ e = delsarteEnergy z A } := by
    refine ⟨0, ?_⟩
    rintro e' ⟨B, hB, rfl⟩
    unfold delsarteEnergy
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hB.nonneg i) (pow_nonneg hz _))
  exact le_trans (csInf_le hbdd ⟨A', hA', rfl⟩) (he z hz)

/-- Section 2 repeats normalization lemma: if a spectrum `A` (with repeats allowed, so
    `A 0 = α ≥ 1`, `A i ≥ 0`, `∑ A_i = M`, `∑ A_i P_j(t_i) ≥ 0`) has `1 ≤ α < 2` and `M ≥ 2`,
    then `A / α` is Delsarte-feasible of mass `M / α > M / 2`, and the total pair energy
    `((α - 1)/2) + delsarteEnergy z A` is at least `SD n (M / 2) z`.
    If `α ≥ 2`, the repeated-word contribution `(α - 1)/2` is already at least `1 / 2`. -/
theorem repeats_never_beat_delsarte {n : ℕ} {M α z : ℝ} {A : Fin (n + 1) → ℝ}
    (hz : 0 ≤ z) (hα : 1 ≤ α) (hA0 : A 0 = α) (hAnonneg : ∀ i, 0 ≤ A i)
    (hMass : ∑ i, A i = M) (hKraw : ∀ j : Fin (n + 1), 0 ≤ ∑ i, A i * krawtchoukNorm n j.1 i.1) :
    (2 ≤ α → (1 / 2 : ℝ) ≤ (α - 1) / 2 + delsarteEnergy z A) ∧
    (α < 2 → 2 ≤ M → SD n (M / 2) z ≤ (α - 1) / 2 + delsarteEnergy z A) := by
  have hE_nonneg : 0 ≤ delsarteEnergy z A := by
    unfold delsarteEnergy
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hAnonneg i) (pow_nonneg hz _))
  constructor
  · intro hα2
    linarith
  · intro hα2 hM2
    have hα_pos : 0 < α := by linarith
    let A' : Fin (n + 1) → ℝ := fun i => A i / α
    have hA' : DelsarteFeasible n (M / α) A' := {
      A0_eq_one := by simp [A', hA0, div_self hα_pos.ne']
      nonneg := fun i => div_nonneg (hAnonneg i) hα_pos.le
      mass_eq := by simp [A', ← Finset.sum_div, hMass]
      krawtchouk_nonneg := fun j => by
        have : ∑ i : Fin (n + 1), A' i * krawtchoukNorm n j.1 i.1 =
            (∑ i, A i * krawtchoukNorm n j.1 i.1) / α := by
          simp [A', div_mul_eq_mul_div, Finset.sum_div]
        rw [this]
        exact div_nonneg (hKraw j) hα_pos.le
    }
    have hM_half : 1 ≤ M / 2 := by linarith
    have hM_le : M / 2 ≤ M / α := by
      rw [div_le_div_iff₀ (by norm_num) hα_pos]
      nlinarith
    have hmono := SD_mono_M hz hM_half hM_le ⟨A', hA'⟩
    have hbdd : BddBelow { e : ℝ | ∃ B : Fin (n + 1) → ℝ,
        DelsarteFeasible n (M / α) B ∧ e = delsarteEnergy z B } := by
      refine ⟨0, ?_⟩
      rintro e' ⟨B, hB, rfl⟩
      unfold delsarteEnergy
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hB.nonneg i) (pow_nonneg hz _))
    have hle_A' : SD n (M / α) z ≤ delsarteEnergy z A' := csInf_le hbdd ⟨A', hA', rfl⟩
    have hE_A' : delsarteEnergy z A' = delsarteEnergy z A / α := by
      unfold delsarteEnergy
      simp only [A', div_mul_eq_mul_div, ← Finset.sum_div]
      ring
    have hE_le : delsarteEnergy z A' ≤ delsarteEnergy z A := by
      rw [hE_A']
      exact div_le_self hE_nonneg hα
    linarith

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
