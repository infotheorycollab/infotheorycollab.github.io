import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.CoarseZero
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Lean.Util.CollectAxioms

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open Filter Set InfoTheory
open scoped ContDiff Topology

/-- A uniform lower bound on the normalized chord separation gives strict
Jensen convexity on all sufficiently short chords of that aspect ratio. -/
theorem prop_coarse_zero_bounded_chords {A₁ A₂ ε κ δ γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hKM : ∀ d ∈ Ioc 0 δ, |binaryDeletionCapacity d - kmPhi A₁ A₂ d| ≤ κ * d ^ (3 - ε)) :
    ∃ δ' ∈ Ioc 0 δ, ∀ d₁ ∈ Ioc 0 δ', ∀ d₂ ∈ Ioc 0 δ', ∀ t ∈ Icc (0 : ℝ) 1,
      γ * (max d₁ d₂) ^ 2 ≤ t * (1 - t) * (d₁ - d₂) ^ 2 →
      0 < jensenDefect binaryDeletionCapacity d₁ d₂ t := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B := 8 * κ * Real.log 2
  let K := 4 * Real.log 2 * |A₂| + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  let δ' := min δ (min 1 (min (γ / (B + 1)) (1 / K)))
  have hδ' : δ' ∈ Ioc 0 δ :=
    ⟨lt_min hδ (lt_min zero_lt_one
      (lt_min (div_pos hγ (by linarith)) (one_div_pos.mpr hK))), min_le_left _ _⟩
  refine ⟨δ', hδ', fun d₁ hd₁ d₂ hd₂ t ht hsep => ?_⟩
  let M := max d₁ d₂
  have hM0 : 0 < M := hd₁.1.trans_le (le_max_left _ _)
  have hMδ : M ≤ δ' := max_le hd₁.2 hd₂.2
  have hM1 : M ≤ 1 := hMδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hMγ : M ≤ γ / (B + 1) := hMδ.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hMK : M ≤ 1 / K := hMδ.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBM : B * M ≤ γ := by
    have h := (le_div_iff₀ (show 0 < B + 1 by linarith)).mp hMγ
    nlinarith only [h, hM0.le]
  have hpow : M ^ (4 - ε) ≤ M ^ (3 : ℕ) := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_ge hM0 hM1 (show ((3 : ℕ) : ℝ) ≤ 4 - ε by norm_num; linarith)
  have hthreshold : B * M ^ (4 - ε) ≤ t * (1 - t) * (d₁ - d₂) ^ 2 := calc
    _ ≤ B * M ^ (3 : ℕ) := mul_le_mul_of_nonneg_left hpow hB
    _ = (B * M) * M ^ 2 := by ring
    _ ≤ γ * M ^ 2 := mul_le_mul_of_nonneg_right hBM (sq_nonneg _)
    _ ≤ _ := hsep
  have hcoef : 0 < 1 / (4 * M * Real.log 2) + A₂ := by
    have hprod := (le_div_iff₀ hK).mp hMK
    have hAbs := neg_abs_le A₂
    have hPos : 0 < 4 * M * Real.log 2 := by positivity
    have hlt : |A₂| < 1 / (4 * M * Real.log 2) := by
      apply (lt_div_iff₀ hPos).mpr
      dsimp [K] at hprod
      nlinarith only [hprod, hM0]
    linarith
  have hChords : 0 < t * (1 - t) * (d₁ - d₂) ^ 2 :=
    (mul_pos hγ (sq_pos_of_pos hM0)).trans_le hsep
  calc
    0 < (1 / (4 * M * Real.log 2) + A₂) * t * (1 - t) * (d₁ - d₂) ^ 2 := by
      simpa only [mul_assoc] using mul_pos hcoef hChords
    _ ≤ jensenDefect binaryDeletionCapacity d₁ d₂ t :=
      prop_coarse_zero_jensen hε0 hε1 hκ hKM ⟨hd₁.1, hd₁.2.trans hδ'.2⟩
        ⟨hd₂.1, hd₂.2.trans hδ'.2⟩ ht.1 ht.2 hthreshold

/-- The upper envelope of the convex minorants on a sufficiently small
interval is itself a convex minorant and lies within the printed error. -/
theorem prop_coarse_zero_greatest_minorant {A₁ A₂ ε κ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hKM : ∀ d ∈ Ioc 0 δ, |binaryDeletionCapacity d - kmPhi A₁ A₂ d| ≤ κ * d ^ (3 - ε)) :
    ∃ δ' ∈ Ioc 0 δ, ∀ D ∈ Ioc 0 δ', ∃ Cmax : ℝ → ℝ,
      ConvexOn ℝ (Ioc 0 D) Cmax ∧
      (∀ d ∈ Ioc 0 D, 0 ≤ binaryDeletionCapacity d - Cmax d ∧
        binaryDeletionCapacity d - Cmax d ≤ 2 * κ * d ^ (3 - ε)) ∧
      ∀ f : ℝ → ℝ, ConvexOn ℝ (Ioc 0 D) f →
        (∀ d ∈ Ioc 0 D, f d ≤ binaryDeletionCapacity d) →
        ∀ d ∈ Ioc 0 D, f d ≤ Cmax d := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K := κ * (3 - ε) * (2 - ε)
  let B := (2 * |A₂| + K + 1) * Real.log 2
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg hκ (by linarith)) (by linarith)
  have hB : 0 < B := by dsimp [B]; positivity
  let δ' := min δ (min 1 (1 / B))
  have hδ' : δ' ∈ Ioc 0 δ :=
    ⟨lt_min hδ (lt_min zero_lt_one (one_div_pos.mpr hB)), min_le_left _ _⟩
  refine ⟨δ', hδ', fun D hD => ?_⟩
  let S := Ioc (0 : ℝ) D
  have hcurv (x : ℝ) (hx : x ∈ Ioo 0 D) :
      0 ≤ 1 / (x * Real.log 2) + 2 * A₂ - κ * (3 - ε) * (2 - ε) * x ^ (1 - ε) := by
    have hxδ' : x ≤ δ' := hx.2.le.trans hD.2
    have hx1 : x ≤ 1 := hxδ'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hxB : x ≤ 1 / B := hxδ'.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hxpow := Real.rpow_le_one hx.1.le hx1 (by linarith : 0 ≤ 1 - ε)
    have hpow := mul_le_mul_of_nonneg_left hxpow hK
    have hxprod := (le_div_iff₀ hB).mp hxB
    have hxl : 0 < x * Real.log 2 := mul_pos hx.1 hL
    have hbig : 2 * |A₂| + K + 1 ≤ 1 / (x * Real.log 2) := by
      apply (le_div_iff₀ hxl).mpr
      dsimp [B] at hxprod
      nlinarith only [hxprod]
    change 0 ≤ 1 / (x * Real.log 2) + 2 * A₂ - K * x ^ (1 - ε)
    linarith only [hbig, hpow, neg_abs_le A₂]
  let χ : ℝ → ℝ := fun x => kmPhi A₁ A₂ x - κ * x ^ (3 - ε)
  have hχ := prop_coarse_zero_minorant hε0 hε1
    (fun d hd => hKM d ⟨hd.1, (hd.2.trans hD.2).trans hδ'.2⟩) hcurv
  let values (d : ℝ) : Set ℝ :=
    {v | ∃ f : ℝ → ℝ, ConvexOn ℝ S f ∧ (∀ x ∈ S, f x ≤ binaryDeletionCapacity x) ∧ f d = v}
  let Cmax : ℝ → ℝ := fun d => sSup (values d)
  have hminorχ : ∀ d ∈ S, χ d ≤ binaryDeletionCapacity d := fun d hd => (hχ.2 d hd).1
  have hne (d : ℝ) : (values d).Nonempty := ⟨χ d, χ, hχ.1, hminorχ, rfl⟩
  have hub (d : ℝ) (hd : d ∈ S) : BddAbove (values d) := by
    refine ⟨binaryDeletionCapacity d, ?_⟩
    rintro _ ⟨f, _, hminor, rfl⟩
    exact hminor _ hd
  have hMax (f : ℝ → ℝ) (hf : ConvexOn ℝ S f)
      (hminor : ∀ d ∈ S, f d ≤ binaryDeletionCapacity d) (d : ℝ) (hd : d ∈ S) :
      f d ≤ Cmax d := le_csSup (hub d hd) ⟨f, hf, hminor, rfl⟩
  refine ⟨Cmax, ⟨convex_Ioc _ _, ?_⟩, ?_, hMax⟩
  · intro x hx y hy a b ha hb hab
    have hxy : a • x + b • y ∈ S := convex_iff_add_mem.mp (convex_Ioc _ _) hx hy ha hb hab
    apply csSup_le (hne _)
    rintro _ ⟨f, hf, hminor, rfl⟩
    exact (hf.2 hx hy ha hb hab).trans (by
      simp only [smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hMax f hf hminor x hx) ha)
        (mul_le_mul_of_nonneg_left (hMax f hf hminor y hy) hb))
  · intro d hd
    have hUpper : Cmax d ≤ binaryDeletionCapacity d := by
      apply csSup_le (hne d)
      rintro _ ⟨f, _, hminor, rfl⟩
      exact hminor d hd
    exact ⟨sub_nonneg.mpr hUpper,
      (sub_le_sub_left (hMax χ hχ.1 hminorχ d hd) _).trans (hχ.2 d hd).2⟩

private theorem reciprocal_power_hasDerivAt {N : ℕ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun d : ℝ => 1 / d ^ N) (-(N : ℝ) / x ^ (N + 1)) x := by
  have hd := Real.hasDerivAt_rpow_const (p := -(N : ℝ)) (Or.inl hx.ne')
  have heq : (fun d : ℝ => 1 / d ^ N) =ᶠ[𝓝 x] fun d => d ^ (-(N : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with d hd
    rw [Real.rpow_neg (le_of_lt hd), Real.rpow_natCast, one_div]
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [show -(N : ℝ) - 1 = -((N + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hx.le, Real.rpow_natCast, div_eq_mul_inv]

/-- For every positive error exponent there is a smooth candidate profile
with that value error and with no interval of convexity adjacent to zero. -/
theorem prop_coarse_zero_arbitrary_power_barrier (A₁ A₂ β : ℝ) (hβ : 0 < β) :
    ∃ g : ℝ → ℝ,
      (∀ k : ℕ, ContDiffOn ℝ k g (Ioi 0)) ∧
      (∀ d ∈ Ioo 0 1, |g d - kmPhi A₁ A₂ d| ≤ d ^ β) ∧
      ∀ δ > 0, ¬ ConvexOn ℝ (Ioo 0 δ) g := by
  let N := max 2 ⌈β⌉₊
  have hN : 2 ≤ N := le_max_left _ _
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hβN : β ≤ (N : ℝ) := (Nat.le_ceil β).trans (by exact_mod_cast le_max_right 2 ⌈β⌉₊)
  let θ : ℝ → ℝ := fun x => 1 / x ^ N
  let g : ℝ → ℝ := fun x => kmPhi A₁ A₂ x + x ^ N * Real.sin (θ x)
  let g₁ : ℝ → ℝ := fun x =>
    log2 x + 1 / Real.log 2 - A₁ + 2 * A₂ * x +
      ((N : ℝ) * x ^ (N - 1) * Real.sin (θ x) - (N : ℝ) / x * Real.cos (θ x))
  have hθ (x : ℝ) (hx : 0 < x) : HasDerivAt θ (-(N : ℝ) / x ^ (N + 1)) x :=
    reciprocal_power_hasDerivAt hx
  have hg (x : ℝ) (hx : 0 < x) : HasDerivAt g (g₁ x) x := by
    have h' := (hasDerivAt_kmPhi A₁ A₂ hx).fun_add ((hasDerivAt_pow N x).fun_mul (hθ x hx).sin)
    refine h'.congr_deriv ?_
    have hcancel : x ^ N * (-(N : ℝ) / x ^ (N + 1)) = -(N : ℝ) / x := by
      rw [pow_succ]
      field_simp [hx.ne'] <;> ring
    dsimp [g₁]
    rw [mul_left_comm (x ^ N), hcancel]
    ring
  refine ⟨g, ?_, ?_, ?_⟩
  · intro k
    refine isOpen_Ioi.contDiffOn_iff.mpr fun x hx => ?_
    have hx0 : 0 < x := hx
    have hlog : ContDiffAt ℝ k (fun x => log2 x) x :=
      (Real.contDiffAt_log.mpr hx0.ne').div_const _
    have hphi : ContDiffAt ℝ k (kmPhi A₁ A₂) x := by
      unfold kmPhi
      exact (((contDiffAt_const.add (contDiffAt_id.mul hlog)).sub
        (contDiffAt_const.mul contDiffAt_id)).add (contDiffAt_const.mul (contDiffAt_id.pow 2)))
    have hθsmooth : ContDiffAt ℝ k θ x := contDiffAt_const.div (contDiffAt_id.pow N)
      (pow_pos hx0 N).ne'
    exact hphi.add ((contDiffAt_id.pow N).mul hθsmooth.sin)
  · intro d hd
    change |kmPhi A₁ A₂ d + d ^ N * Real.sin (θ d) - kmPhi A₁ A₂ d| ≤ _
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hd.1 N)]
    calc
      _ ≤ d ^ N * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg hd.1.le N)
      _ ≤ d ^ β := by
        rw [mul_one, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2.le hβN
  · intro δ hδ hconv
    let phase : ℕ → ℝ := fun k => Real.pi / 2 + 2 * Real.pi * (k : ℝ)
    let point : ℕ → ℝ := fun k => phase k ^ (-(1 / (N : ℝ)))
    have hPhase (k : ℕ) : 0 < phase k := by dsimp [phase]; positivity
    have hPt (k : ℕ) : 0 < point k := Real.rpow_pos_of_pos (hPhase k) _
    have hPhLim : Tendsto phase atTop atTop := by
      refine tendsto_atTop_add_const_left _ _ ?_
      exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have hPtLim : Tendsto point atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hNR)).comp hPhLim
    have hPeaks (k : ℕ) : θ (point k) = phase k := by
      dsimp only [θ, point]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hPhase k).le,
        show -(1 / (N : ℝ)) * (N : ℝ) = -1 by field_simp [hNR.ne'],
        Real.rpow_neg_one, one_div, inv_inv]
    let scaled : ℝ → ℝ := fun x =>
      x ^ (N + 1) / Real.log 2 + 2 * A₂ * x ^ (N + 2) +
        (N : ℝ) * (N - 1 : ℕ) * x ^ (2 * N) - (N : ℝ) ^ 2
    have hScaled0 : scaled 0 = -(N : ℝ) ^ 2 := by
      simp [scaled, zero_pow (by omega : N + 1 ≠ 0), zero_pow (by omega : N + 2 ≠ 0),
        zero_pow (by omega : 2 * N ≠ 0)]
    have hScaledLim : Tendsto (fun k => scaled (point k)) atTop (𝓝 (-(N : ℝ) ^ 2)) := by
      have hCon : Continuous scaled := by dsimp [scaled]; fun_prop
      rw [← hScaled0]
      exact (hCon.continuousAt (x := 0)).tendsto.comp hPtLim
    have hSmall := hPtLim.eventually (Iio_mem_nhds hδ)
    have hNegative := hScaledLim.eventually (Iio_mem_nhds (neg_lt_zero.mpr (sq_pos_of_pos hNR)))
    obtain ⟨k, hkδ, hkScaled⟩ := (hSmall.and hNegative).exists
    let x := point k
    have hx : 0 < x := hPt k
    have hxδ : x ∈ Ioo 0 δ := ⟨hx, hkδ⟩
    have hsn : Real.sin (θ x) = 1 := by
      rw [show θ x = phase k from hPeaks k]
      dsimp [phase]
      rw [show Real.pi / 2 + 2 * Real.pi * (k : ℝ) =
        Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hcs : Real.cos (θ x) = 0 := by
      rw [show θ x = phase k from hPeaks k]
      dsimp [phase]
      rw [show Real.pi / 2 + 2 * Real.pi * (k : ℝ) =
        Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
    have hD₁ := (((hasDerivAt_pow (N - 1) x).const_mul (N : ℝ)).fun_mul (hθ x hx).sin)
    have hD₂ := (((hasDerivAt_const x (N : ℝ)).fun_div (hasDerivAt_id' x) hx.ne').fun_mul (hθ x hx).cos)
    have heqF : deriv g =ᶠ[𝓝 x] g₁ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using (hg y hy).deriv
    have hsecond : deriv (deriv g) x = 1 / (x * Real.log 2) + 2 * A₂ +
          (N : ℝ) * (N - 1 : ℕ) * x ^ (N - 2) - (N : ℝ) ^ 2 / x ^ (N + 2) := by
      rw [heqF.deriv_eq]
      have hd := ((hasDerivAt_kmPhi_deriv A₁ A₂ hx).fun_add (hD₁.fun_sub hD₂)).deriv
      change deriv g₁ x = _ at hd
      rw [hd]
      simp only [hsn, hcs, mul_one, mul_zero, zero_mul, add_zero, zero_add,
        neg_one_mul, neg_div, neg_neg, show N - 1 - 1 = N - 2 by omega]
      have hfactor : (N : ℝ) / x * ((N : ℝ) / x ^ (N + 1)) =
          (N : ℝ) ^ 2 / x ^ (N + 2) := by
        rw [pow_succ x (N + 1)]
        field_simp [hx.ne'] <;> ring
      rw [hfactor]
      ring
    have hmul : x ^ (N + 2) * deriv (deriv g) x = scaled x := by
      rw [hsecond]
      dsimp [scaled]
      have hnorm1 : x ^ (N + 2) * (1 / (x * Real.log 2)) = x ^ (N + 1) / Real.log 2 := by
        rw [pow_succ x (N + 1)]
        field_simp [hx.ne', (Real.log_pos one_lt_two).ne']
      have hnorm2 : x ^ (N + 2) * x ^ (N - 2) = x ^ (2 * N) := by
        rw [← pow_add, show N + 2 + (N - 2) = 2 * N by omega]
      have hnorm3 : x ^ (N + 2) * ((N : ℝ) ^ 2 / x ^ (N + 2)) = (N : ℝ) ^ 2 := by
        field_simp [hx.ne']
      calc
        _ = x ^ (N + 2) * (1 / (x * Real.log 2)) + 2 * A₂ * x ^ (N + 2) +
            (N : ℝ) * (N - 1 : ℕ) * (x ^ (N + 2) * x ^ (N - 2)) -
              x ^ (N + 2) * ((N : ℝ) ^ 2 / x ^ (N + 2)) := by ring
        _ = _ := by rw [hnorm1, hnorm2, hnorm3]
    have hmono := hconv.monotoneOn_deriv (fun y hy => (hg y hy.1).differentiableAt)
    have hNonneg : 0 ≤ derivWithin (deriv g) (Ioo 0 δ) x := hmono.derivWithin_nonneg
    rw [derivWithin_of_isOpen isOpen_Ioo hxδ] at hNonneg
    have hcontra := mul_nonneg (pow_nonneg hx.le (N + 2)) hNonneg
    rw [hmul] at hcontra
    exact (not_lt_of_ge hcontra) hkScaled

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``prop_coarse_zero_bounded_chords, ``prop_coarse_zero_greatest_minorant,
      ``prop_coarse_zero_arbitrary_power_barrier] do
    for ax in ← Lean.collectAxioms decl do
      unless ax ∈ allowed do
        throwError "{decl} uses non-standard axiom: {ax}"

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
