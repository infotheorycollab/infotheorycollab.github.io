import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxCappedSpectra
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

/-!
# Primal energy bound from box-capped spectra

An exact binomial Chernoff estimate controls the energy of a box-capped spectrum.
A uniform positive lower bound on the LP optimum justifies taking its logarithm.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Filter Topology

private lemma sum_binomWeight_mul_pow (n : ℕ) (u : ℝ) :
    ∑ i : Fin (n + 1), binomWeight n i.1 * u ^ i.1 = ((1 + u) / 2) ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => binomWeight n i * u ^ i) (n + 1)]
  unfold binomWeight
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, div_pow]
  rw [add_comm 1 u, add_pow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- Finite Chernoff bound over the actual binomial shells. -/
theorem binom_shell_tail_chernoff (n : ℕ) {z u d : ℝ} (hz : 0 < z) (hzu : z ≤ u) :
    ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (n : ℝ) * d ≤ (i.1 : ℝ)),
        binomWeight n i.1 * z ^ i.1 ≤
      ((1 + u) / 2) ^ n * (z / u) ^ ((n : ℝ) * d) := by
  let T := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (n : ℝ) * d ≤ (i.1 : ℝ))
  have hu := hz.trans_le hzu
  have hratio_pos := div_pos hz hu
  have hratio_le := (div_le_one hu).mpr hzu
  have hweight (i : Fin (n + 1)) : 0 ≤ binomWeight n i.1 := by unfold binomWeight; positivity
  have hterm (i : Fin (n + 1)) (hi : i ∈ T) :
      binomWeight n i.1 * z ^ i.1 ≤
        (binomWeight n i.1 * u ^ i.1) * (z / u) ^ ((n : ℝ) * d) := by
    have hi' : (n : ℝ) * d ≤ (i.1 : ℝ) := (Finset.mem_filter.mp hi).2
    have ht : (z / u) ^ i.1 ≤ (z / u) ^ ((n : ℝ) * d) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le hi'
    have huz : u * (z / u) = z := by rw [mul_comm, div_mul_cancel₀ _ hu.ne']
    calc
      _ = (binomWeight n i.1 * u ^ i.1) * (z / u) ^ i.1 := by
        rw [mul_assoc, ← mul_pow, huz]
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (mul_nonneg (hweight i) (pow_nonneg hu.le _))
  change ∑ i ∈ T, binomWeight n i.1 * z ^ i.1 ≤ _
  calc
    _ ≤ ∑ i ∈ T, (binomWeight n i.1 * u ^ i.1) * (z / u) ^ ((n : ℝ) * d) :=
      Finset.sum_le_sum hterm
    _ ≤ ∑ i : Fin (n + 1), (binomWeight n i.1 * u ^ i.1) * (z / u) ^ ((n : ℝ) * d) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun i _ _ =>
        mul_nonneg (mul_nonneg (hweight i) (pow_nonneg hu.le _)) (Real.rpow_nonneg hratio_pos.le _)
    _ = _ := by rw [← Finset.sum_mul, sum_binomWeight_mul_pow]

/-- The optimized finite shell bound. The tilt is zero when `d ≤ q`; otherwise
it sets the tilted relative distance to `d`. -/
theorem binom_shell_tail_le_rpow_Gz (n : ℕ) {z d : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hd1 : d < 1) :
    ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (n : ℝ) * d ≤ (i.1 : ℝ)),
        binomWeight n i.1 * z ^ i.1 ≤
      (2 : ℝ) ^ (-(n : ℝ) * Gz z (max (qParam z) d)) := by
  let v := max (qParam z) d
  let u := v / (1 - v)
  have hv0 : 0 < v := (qParam_pos hz0).trans_le (le_max_left _ _)
  have hv1 : v < 1 := max_lt (lt_trans (qParam_lt_half hz0 hz1) (by norm_num)) hd1
  have h1v := sub_pos.mpr hv1
  have hu : 0 < u := div_pos hv0 h1v
  have h1z : 0 < 1 + z := by positivity
  have hvq : qParam z ≤ v := le_max_left _ _
  have hq_eq : qParam z * (1 + z) = z := div_mul_cancel₀ _ h1z.ne'
  have hzu : z ≤ u := by
    apply (le_div_iff₀ h1v).mpr
    nlinarith [mul_le_mul_of_nonneg_right hvq h1z.le, hq_eq]
  have htilt : (z / u) ^ ((n : ℝ) * d) = (z / u) ^ ((n : ℝ) * v) := by
    by_cases hdq : d ≤ qParam z
    · have heq : v = qParam z := max_eq_left hdq
      have huz : u = z := by
        apply (div_eq_iff h1v.ne').mpr
        rw [heq]
        nlinarith [hq_eq]
      simp [huz, hz0.ne']
    · have heq : v = d := max_eq_right (le_of_not_ge hdq)
      rw [heq]
  have h1u : 1 + u = 1 / (1 - v) := by
    dsimp [u]
    field_simp [h1v.ne']; ring
  have hlog_u : log2 u = log2 v - log2 (1 - v) := log2_div hv0.ne' h1v.ne'
  let P := ((1 + u) / 2) ^ n * (z / u) ^ ((n : ℝ) * v)
  have hP : 0 < P := by dsimp [P]; positivity
  have hlog_P : log2 P = -(n : ℝ) * Gz z v := by
    dsimp only [P]
    rw [log2_mul (by positivity) (by positivity), log2_pow, log2_rpow (div_pos hz0 hu),
      log2_div (by positivity : (1 + u : ℝ) ≠ 0) (by norm_num), log2_two,
      log2_div hz0.ne' hu.ne', hlog_u, h1u, log2_div one_ne_zero h1v.ne', log2_one]
    rw [Gz, bParam, h2_eq]
    ring
  have hP_eq : P = (2 : ℝ) ^ (-(n : ℝ) * Gz z v) := by
    have hlog_rhs : log2 ((2 : ℝ) ^ (-(n : ℝ) * Gz z v)) = -(n : ℝ) * Gz z v := by
      rw [log2_rpow (by norm_num), log2_two, mul_one]
    have h := hlog_P.trans hlog_rhs.symm
    unfold log2 at h
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr hP)
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
      ((div_left_inj₀ log2_pos_log2.ne').mp h)
  exact (binom_shell_tail_chernoff n hz0 hzu).trans (by rw [htilt, ← hP_eq])

private lemma delsarte_mass_off_diagonal {n : ℕ} {M : ℝ} {A : Fin (n + 1) → ℝ}
    (hA : DelsarteFeasible n M A) :
    ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1), A i = M - 1 := by
  have hfilter : (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1) =
      Finset.univ.erase 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun hi he => by simp [he] at hi,
      fun hi => Nat.pos_of_ne_zero fun he => hi (Fin.ext he)⟩
  rw [hfilter]
  have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1))) A (Finset.mem_univ 0)
  rw [hA.A0_eq_one, hA.mass_eq] at hs
  linarith

/-- Every feasible vector has energy at least half its off-diagonal mass times `z^n`. -/
theorem delsarteEnergy_ge_mass_mul_pow {n : ℕ} {M z : ℝ} {A : Fin (n + 1) → ℝ}
    (hz0 : 0 < z) (hz1 : z ≤ 1) (hA : DelsarteFeasible n M A) :
    (M - 1) * z ^ n / 2 ≤ delsarteEnergy z A := by
  unfold delsarteEnergy
  have hsum : (M - 1) * z ^ n ≤
      ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1), A i * z ^ i.1 := by
    rw [← delsarte_mass_off_diagonal hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hA.nonneg i)
    rw [← Real.rpow_natCast z n, ← Real.rpow_natCast z i.1]
    exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by exact_mod_cast Nat.le_of_lt_succ i.2)
  linarith

private lemma delsarte_energy_bdd_below (n : ℕ) (M : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    BddBelow {e : ℝ | ∃ A : Fin (n + 1) → ℝ,
      DelsarteFeasible n M A ∧ e = delsarteEnergy z A} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  unfold delsarteEnergy
  exact mul_nonneg (by norm_num) <| Finset.sum_nonneg fun i _ =>
    mul_nonneg (hA.nonneg i) (pow_nonneg hz _)

/-- A lower bound on the LP optimum, obtained from the total off-diagonal mass. -/
theorem SD_ge_mass_mul_pow {n : ℕ} {M z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hfeasible : ∃ A : Fin (n + 1) → ℝ, DelsarteFeasible n M A) :
    (M - 1) * z ^ n / 2 ≤ SD n M z := by
  obtain ⟨A, hA⟩ := hfeasible
  unfold SD
  have hne : {e : ℝ | ∃ B : Fin (n + 1) → ℝ,
      DelsarteFeasible n M B ∧ e = delsarteEnergy z B}.Nonempty :=
    ⟨delsarteEnergy z A, A, hA, rfl⟩
  apply le_csInf hne
  rintro _ ⟨B, hB, rfl⟩
  exact delsarteEnergy_ge_mass_mul_pow hz0 hz1 hB

/-- A box-capped spectrum gives a finite upper bound on the energy optimum. -/
theorem SD_le_box_capped_shell_tail {n : ℕ} {M z d : ℝ} {A : Fin (n + 1) → ℝ}
    (hz : 0 ≤ z) (hnd : 0 < (n : ℝ) * d) (hA : DelsarteFeasible n M A)
    (hzero : ∀ i, 0 < i.1 → (i.1 : ℝ) < (n : ℝ) * d → A i = 0)
    (hcap : ∀ i, 0 < i.1 → A i ≤ 2 * M * binomWeight n i.1) :
    SD n M z ≤ M * ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter
      (fun i => (n : ℝ) * d ≤ (i.1 : ℝ)), binomWeight n i.1 * z ^ i.1 := by
  let T := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (n : ℝ) * d ≤ (i.1 : ℝ))
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1), A i * z ^ i.1 =
      ∑ i ∈ T, A i * z ^ i.1 := by
    unfold T
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (n : ℝ) * d ≤ (i.1 : ℝ)
    · have hip := Nat.cast_pos.mp (hnd.trans_le hi)
      simp [hi, hip]
    · by_cases hip : 0 < i.1
      · simp [hi, hip, hzero i hip (lt_of_not_ge hi)]
      · simp [hi, hip]
  have hsum_cap : ∑ i ∈ T, A i * z ^ i.1 ≤
      (2 * M) * ∑ i ∈ T, binomWeight n i.1 * z ^ i.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hip := Nat.cast_pos.mp (hnd.trans_le (Finset.mem_filter.mp hi).2)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hcap i hip) (pow_nonneg hz _)
  calc
    _ ≤ delsarteEnergy z A := csInf_le (delsarte_energy_bdd_below n M hz) ⟨A, hA, rfl⟩
    _ = (1 / 2) * ∑ i ∈ T, A i * z ^ i.1 := by rw [delsarteEnergy, hsum]
    _ ≤ (1 / 2) * ((2 * M) * ∑ i ∈ T, binomWeight n i.1 * z ^ i.1) :=
      mul_le_mul_of_nonneg_left hsum_cap (by norm_num)
    _ = _ := by ring

/-- For a blocklength with a box-capped witness, the finite normalized log is bounded
on both sides. The upper bound controls the finiteness of the real liminf. -/
theorem SD_exponent_bracket_of_box_capped {n : ℕ} {z R d : ℝ} (hn : 0 < n)
    (hz0 : 0 < z) (hz1 : z < 1) (hR : 0 < R) (hd0 : 0 < d) (hd1 : d < 1)
    {A : Fin (n + 1) → ℝ} (hA : DelsarteFeasible n (Mn n R : ℝ) A)
    (hzero : ∀ i, 0 < i.1 → (i.1 : ℝ) < (n : ℝ) * d → A i = 0)
    (hcap : ∀ i, 0 < i.1 → A i ≤ 2 * (Mn n R : ℝ) * binomWeight n i.1) :
    let f := -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z)
    Gz z (max (qParam z) d) - R - 1 / (n : ℝ) ≤ f ∧ f ≤ bParam z + 1 := by
  intro f
  let G := Gz z (max (qParam z) d)
  let M : ℝ := Mn n R
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  have hpow : 1 < (2 : ℝ) ^ ((n : ℝ) * R) := Real.one_lt_rpow (by norm_num) (mul_pos hn0 hR)
  have hceil_le : (2 : ℝ) ^ ((n : ℝ) * R) ≤ M := Nat.le_ceil _
  have hM2 : 2 ≤ M := by
    have hM : 1 < (Mn n R : ℝ) := hpow.trans_le hceil_le
    have hM' : 1 < Mn n R := by exact_mod_cast hM
    change (2 : ℝ) ≤ (Mn n R : ℝ)
    exact_mod_cast (show (2 : ℕ) ≤ Mn n R from Nat.succ_le_of_lt hM')
  have hM_le : M ≤ (2 : ℝ) ^ ((n : ℝ) * R + 1) := by
    calc
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) * 2 := by linarith [hpow.le]
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hSD_lower : z ^ n / 2 ≤ SD n M z := by
    calc
      _ ≤ (M - 1) * z ^ n / 2 := by
        simpa only [one_mul] using div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ M - 1 by linarith) (pow_nonneg hz0.le n))
          (by norm_num : (0 : ℝ) ≤ 2)
      _ ≤ _ := SD_ge_mass_mul_pow hz0 hz1.le ⟨A, hA⟩
  have hSD_pos := (show 0 < z ^ n / 2 by positivity).trans_le hSD_lower
  have hSD_upper : SD n M z ≤ (2 : ℝ) ^ ((n : ℝ) * (R - G) + 1) := by
    calc
      _ ≤ M * ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter
          (fun i => (n : ℝ) * d ≤ (i.1 : ℝ)), binomWeight n i.1 * z ^ i.1 :=
        SD_le_box_capped_shell_tail hz0.le (mul_pos hn0 hd0) hA hzero hcap
      _ ≤ M * (2 : ℝ) ^ (-(n : ℝ) * G) :=
        mul_le_mul_of_nonneg_left (binom_shell_tail_le_rpow_Gz n hz0 hz1 hd1) (by linarith)
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R + 1) * (2 : ℝ) ^ (-(n : ℝ) * G) :=
        mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = _ := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring
  have hnonpos : -(1 / (n : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
  constructor
  · have hlog := log2_le_log2 hSD_pos hSD_upper
    rw [log2_rpow (by norm_num), log2_two, mul_one] at hlog
    calc
      G - R - 1 / (n : ℝ) = -(1 / (n : ℝ)) * ((n : ℝ) * (R - G) + 1) := by
        field_simp [hn0.ne']; ring
      _ ≤ f := mul_le_mul_of_nonpos_left hlog hnonpos
  · have hlog := log2_le_log2 (show 0 < z ^ n / 2 by positivity) hSD_lower
    rw [log2_div (pow_ne_zero _ hz0.ne') (by norm_num), log2_pow, log2_two] at hlog
    calc
      f ≤ -(1 / (n : ℝ)) * ((n : ℝ) * log2 z - 1) := mul_le_mul_of_nonpos_left hlog hnonpos
      _ = bParam z + 1 / (n : ℝ) := by
        rw [bParam]
        field_simp [hn0.ne']; ring
      _ ≤ bParam z + 1 := add_le_add_right ((div_le_one hn0).mpr hn1) (bParam z)

/-- A fixed box cutoff gives a lower bound on the actual LP liminf, with the real
liminf and limsup both supported by eventually bounded normalized logarithms. -/
theorem FD_minus_ge_of_eventually_box_capped {z R d : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hR : 0 < R) (hd0 : 0 < d) (hd1 : d < 1)
    (hboxes : ∀ᶠ n : ℕ in atTop, ∃ A : Fin (n + 1) → ℝ, DelsarteFeasible n (Mn n R : ℝ) A ∧
      (∀ i, 0 < i.1 → (i.1 : ℝ) < (n : ℝ) * d → A i = 0) ∧
      (∀ i, 0 < i.1 → A i ≤ 2 * (Mn n R : ℝ) * binomWeight n i.1)) :
    Gz z (max (qParam z) d) - R ≤ FD_minus z R ∧ FD_minus z R ≤ FD_plus z R := by
  let L := Gz z (max (qParam z) d) - R
  let f (n : ℕ) := -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z)
  have hev : ∀ᶠ n : ℕ in atTop, L - 1 / (n : ℝ) ≤ f n ∧ f n ≤ bParam z + 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hboxes] with n hn hboxes_n
    obtain ⟨A, hA, hzero, hcap⟩ := hboxes_n
    exact SD_exponent_bracket_of_box_capped hn hz0 hz1 hR hd0 hd1 hA hzero hcap
  have hlim : Tendsto (fun n : ℕ => L - 1 / (n : ℝ)) atTop (𝓝 L) := by
    have hconst : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
    simpa only [sub_zero] using hconst.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hupper : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (hev.mono fun _ h => h.2)
  have hlower : IsBoundedUnder (· ≥ ·) atTop f := by
    refine isBoundedUnder_of_eventually_ge (a := L - 1) ?_
    have hlt : L - 1 < L := by linarith
    filter_upwards [hev, hlim.eventually (Ioi_mem_nhds hlt)] with n hn hL
    exact (show L - 1 < L - 1 / (n : ℝ) from hL).le.trans hn.1
  change L ≤ liminf f atTop ∧ liminf f atTop ≤ limsup f atTop
  refine ⟨?_, Filter.liminf_le_limsup hupper hlower⟩
  apply le_of_forall_lt
  intro a ha
  obtain ⟨b, hab, hb⟩ := exists_between ha
  refine hab.trans_le (Filter.le_liminf_of_le hupper.isCoboundedUnder_ge ?_)
  filter_upwards [hev, hlim.eventually (Ioi_mem_nhds hb)] with n hn hb'
  exact (show b < L - 1 / (n : ℝ) from hb').le.trans hn.1

/-- The primal half of the exact asymptotic energy theorem. Only the concentration
and right-derivative data used for the box-capped spectra are required. -/
theorem box_capped_primal_exponent {dInv : ℝ → ℝ} (H : SalmonBoxConcentration dInv)
    {z R : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hR0 : 0 < R) (hR1 : R < 1)
    (hInv0 : 0 < dInv R) (hInv1 : dInv R ≤ 1) :
    Gz z (max (qParam z) (dInv R)) - R ≤ FD_minus z R ∧ FD_minus z R ≤ FD_plus z R := by
  have hfixed (d : ℝ) (hd0 : 0 < d) (hd : d < dInv R) :=
    FD_minus_ge_of_eventually_box_capped hz0 hz1 hR0 hd0 (hd.trans_le hInv1)
      (box_capped_spectra H hR0 hR1 hd0 hd)
  refine ⟨?_, (hfixed (dInv R / 2) (by positivity) (by linarith)).2⟩
  have hcont_Gz : Continuous (Gz z) := by
    unfold Gz h2
    fun_prop
  have hmax : Continuous (fun d : ℝ => max (qParam z) d) := continuous_const.max continuous_id
  have hcont : Continuous (fun d : ℝ => Gz z (max (qParam z) d) - R) :=
    (hcont_Gz.comp hmax).sub continuous_const
  have hlim : Tendsto (fun d : ℝ => Gz z (max (qParam z) d) - R) (𝓝[<] (dInv R))
      (𝓝 (Gz z (max (qParam z) (dInv R)) - R)) := hcont.continuousAt.continuousWithinAt
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT hInv0] with d hd
  exact (hfixed d hd.1 hd.2).1

/-- Specialization to the inverse and concentration data of the manuscript hypothesis. -/
theorem FD_minus_ge_of_salmon_box_capped (H : SalmonHypothesisH1) {z R : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hR0 : 0 < R) (hR1 : R < 1) :
    Gz z (max (qParam z) (H.dInv R)) - R ≤ FD_minus z R ∧ FD_minus z R ≤ FD_plus z R := by
  obtain ⟨hd0, hd1⟩ := H.dInv_mem R hR0 hR1
  exact box_capped_primal_exponent H.boxConcentration hz0 hz1 hR0 hR1 hd0 (by linarith)

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``binom_shell_tail_chernoff, ``binom_shell_tail_le_rpow_Gz,
      ``delsarteEnergy_ge_mass_mul_pow, ``SD_ge_mass_mul_pow, ``SD_le_box_capped_shell_tail,
      ``SD_exponent_bracket_of_box_capped, ``FD_minus_ge_of_eventually_box_capped,
      ``box_capped_primal_exponent, ``FD_minus_ge_of_salmon_box_capped] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
