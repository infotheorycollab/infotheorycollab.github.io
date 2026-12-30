import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierWeights
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CitedInputs
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Complexified Balance Fibers, Boundary Contact, and Laplace Extraction (Section V)

Formalizes Section V and Appendix C of *Oscillations in LZ78 Redundancy for Markov Sources*:
1. **Complex right-half-plane square-root coercivity** (`re_sqrt_ge`):
   for `z ∈ ℂ` with `0 ≤ z.re`, `√(‖z‖ / 2) ≤ (z ^ (1/2 : ℂ)).re`, giving compact sublevel sets
   of `z ↦ ∑_i Re((z i)^{1/2})` on `ℍ^m`.
2. **Boundary contact existence** (`irredCurve_has_finite_boundary_point`):
   every relatively closed irreducible analytic curve `C ⊂ ℍ^m` (`m ≥ 1`) has a finite boundary
   point `p ∈ closure C \ ℍ^m` (via Demailly II.4.19/5.9).
3. **Laplace series uniqueness via Weierstrass polynomial density on `[0, 1]`**
   (`laplace_geometric_uniqueness`):
   for any finite-base geometric rate family `λ_{r, n} = r Q^n` (`Q > 1`, `r > 0`) with
   absolutely convergent Laplace series `∑_{r, n} c_{r, n} e^{-λ_{r, n} t} = 0` for all `t > 0`,
   the combined coefficient at every rate `μ > 0` vanishes.
4. **Monic Weierstrass polynomial derivative reduction** (`monic_poly_min_vanishing_deriv`):
   differentiating a monic polynomial `P₀(ζ, R, D) = D^d + ∑_{k<d} c_k(ζ, R) D^k` in `D`
   produces a vanishing relation whose `D`-derivative is not identically zero.
5. **Isolated fibers preclude a constant lattice profile** (`isolated_fibers_preclude_constant_B`):
   summing the extracted rate-group identities over `[1, Q)` uses `∑_j α_j = 1` and
   `∑_j β_{j, l} = 0` to obtain `0 = a ∑_{i ∈ I} r_i`, contradicting `a ≠ 0` and `r_i > 0`.
-/

noncomputable section

open Finset Filter Topology Set Complex
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-! ### 1. Square-Root Coercivity and Existence of a Finite Boundary Point -/

/-- For `z ∈ ℂ` with `0 ≤ z.re`, `√(‖z‖ / 2) ≤ (z ^ (1/2 : ℂ)).re`. -/
lemma re_cpow_half_ge {z : ℂ} (hz : 0 ≤ z.re) :
    Real.sqrt (‖z‖ / 2) ≤ (z ^ ((1 / 2 : ℝ) : ℂ)).re := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [Complex.cpow_def_of_ne_zero hz0]
    have harg_le : |z.arg| ≤ Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      have hle_pi : |z.arg| ≤ Real.pi :=
        abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
      have hcos_neg : Real.cos |z.arg| < 0 := by
        have hlt := Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hle_pi⟩ hgt
        rwa [Real.cos_pi_div_two] at hlt
      rw [Real.cos_abs, Complex.cos_arg hz0] at hcos_neg
      exact not_lt_of_ge (div_nonneg hz (norm_nonneg z)) hcos_neg
    have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (z.arg / 2) := by
      have h1 : |z.arg / 2| ≤ Real.pi / 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h2 : Real.cos (Real.pi / 4) ≤ Real.cos (z.arg / 2) := by
        rw [← Real.cos_abs (z.arg / 2)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
      rwa [Real.cos_pi_div_four] at h2
    have hre1 : (Complex.log z * ((1 / 2 : ℝ) : ℂ)).re = Real.log ‖z‖ / 2 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re]; ring
    have him1 : (Complex.log z * ((1 / 2 : ℝ) : ℂ)).im = z.arg / 2 := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]; ring
    rw [Complex.exp_re, hre1, him1]
    have hexp_sqrt : Real.exp (Real.log ‖z‖ / 2) = Real.sqrt ‖z‖ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hz0), mul_one_div]
    rw [hexp_sqrt]
    have hprod : Real.sqrt ‖z‖ * (Real.sqrt 2 / 2) = Real.sqrt (‖z‖ / 2) := by
      have h2 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
        have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        field_simp [hpos.ne']
        rw [Real.sq_sqrt (by norm_num)]
      rw [h2, Real.sqrt_div (norm_nonneg z), div_eq_mul_inv]
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left hcos_ge (Real.sqrt_nonneg _)

/-- **Section V.A (Boundary Contact Existence):**
Every relatively closed irreducible analytic curve `C ⊂ ℍ^m` (`m ≥ 1`) must have a finite
boundary point `p ∈ closure C \ ℍ^m`. -/
theorem irredCurve_has_finite_boundary_point (D : DemaillyAnalyticSetInput)
    {m : ℕ} (_hm : 1 ≤ m) {C : Set (Fin m → ℂ)}
    (hC : D.IsIrredCurve (RightHalfPlanePow m) C)
    (hclosed_in : IsClosed { z : RightHalfPlanePow m | (z : Fin m → ℂ) ∈ C }) :
    (closure C \ RightHalfPlanePow m).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  -- Then `closure C ⊆ RightHalfPlanePow m`, so `C` is closed in `ℂ^m`!
  have hC_closed : IsClosed C := by
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro z hz
    have hzR : z ∈ RightHalfPlanePow m := hemp hz
    -- Since `C` is closed in `RightHalfPlanePow m` and `z ∈ closure C ∩ RightHalfPlanePow m`, `z ∈ C`.
    have hsub : IsClosed ((Subtype.val : RightHalfPlanePow m → (Fin m → ℂ)) ⁻¹' C) := hclosed_in
    rw [isClosed_induced_iff] at hsub
    obtain ⟨F, hFclosed, hFeq⟩ := hsub
    have hCF : C ⊆ F := fun w hw => by
      have hwR : w ∈ RightHalfPlanePow m := D.irredCurve_subset hC hw
      have : (⟨w, hwR⟩ : RightHalfPlanePow m) ∈ Subtype.val ⁻¹' C := hw
      rw [← hFeq] at this
      exact this
    have hzF : z ∈ F := hFclosed.closure_subset_iff.mpr hCF hz
    have : (⟨z, hzR⟩ : RightHalfPlanePow m) ∈ Subtype.val ⁻¹' F := hzF
    rwa [hFeq] at this
  -- Consider `φ(z) = ∑_i (z i)^{1/2}`, holomorphic on `ℍ^m`.
  let φ : (Fin m → ℂ) → ℂ := fun z => ∑ i : Fin m, (z i) ^ ((1 / 2 : ℝ) : ℂ)
  have hφ_holo : ScalarHolomorphicOn φ (RightHalfPlanePow m) := by
    unfold ScalarHolomorphicOn
    intro z hz
    refine DifferentiableWithinAt.fun_sum fun i _ => ?_
    have hre : 0 < (z i).re := hz i
    have hslit : z i ∈ Complex.slitPlane := Or.inl hre
    have hdiff_exp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.log w * ((1 / 2 : ℝ) : ℂ))) (z i) :=
      ((Complex.differentiableAt_log hslit).mul_const _).cexp
    have hev : (fun w : ℂ => w ^ ((1 / 2 : ℝ) : ℂ)) =ᶠ[𝓝 (z i)]
        (fun w : ℂ => Complex.exp (Complex.log w * ((1 / 2 : ℝ) : ℂ))) := by
      have hne_nhds : { w : ℂ | w ≠ 0 } ∈ 𝓝 (z i) :=
        isOpen_ne.mem_nhds (by intro h0; rw [h0] at hre; simp at hre)
      filter_upwards [hne_nhds] with w hw
      exact Complex.cpow_def_of_ne_zero hw _
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => w ^ ((1 / 2 : ℝ) : ℂ)) (z i) :=
      hdiff_exp.congr_of_eventuallyEq hev
    exact (hdiff.comp z (ContinuousLinearMap.proj (R := ℂ) i).differentiableAt).differentiableWithinAt
  have hC_ne : C.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    exact D.irredCurve_uncountable hC (h0 ▸ Set.countable_empty)
  obtain ⟨z0, hz0⟩ := hC_ne
  let M0 : ℝ := (φ z0).re
  let K : Set (Fin m → ℂ) := { z ∈ C | (φ z).re ≤ M0 }
  have hK_ne : K.Nonempty := ⟨z0, hz0, le_refl M0⟩
  have hφ_cont : ContinuousOn (fun z => (φ z).re) C :=
    (Complex.continuous_re.continuousOn.comp hφ_holo.continuousOn (mapsTo_univ _ _)).mono
      (D.irredCurve_subset hC)
  have hK_closed : IsClosed K := by
    change IsClosed (C ∩ ((fun z => (φ z).re) ⁻¹' Set.Iic M0))
    exact hφ_cont.preimage_isClosed_of_isClosed hC_closed isClosed_Iic
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2 * max 0 M0 ^ 2, fun z ⟨hzC, hzM⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hre_nonneg : ∀ j : Fin m, 0 ≤ ((z j) ^ ((1 / 2 : ℝ) : ℂ)).re := fun j =>
      le_trans (Real.sqrt_nonneg _) (re_cpow_half_ge (le_of_lt (D.irredCurve_subset hC hzC j)))
    have hsqrt_le : Real.sqrt (‖z i‖ / 2) ≤ (φ z).re := by
      calc Real.sqrt (‖z i‖ / 2)
          ≤ ((z i) ^ ((1 / 2 : ℝ) : ℂ)).re := re_cpow_half_ge (le_of_lt (D.irredCurve_subset hC hzC i))
        _ ≤ ∑ j : Fin m, ((z j) ^ ((1 / 2 : ℝ) : ℂ)).re :=
            Finset.single_le_sum (fun j _ => hre_nonneg j) (Finset.mem_univ i)
        _ = (φ z).re := by simp [φ, Complex.re_sum]
    have hle_max : Real.sqrt (‖z i‖ / 2) ≤ max 0 M0 := hsqrt_le.trans (hzM.trans (le_max_right 0 M0))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_max 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  -- `Re ∘ φ` attains its global minimum on `K` (hence on `C`!).
  obtain ⟨zMin, hzMin_K, hzMin_le⟩ :=
    hK_comp.exists_isMinOn hK_ne (hφ_cont.mono fun _ h => h.1)
  have hglob_min : ∀ z ∈ C, (φ zMin).re ≤ (φ z).re := fun z hz => by
    by_cases hle : (φ z).re ≤ M0
    · exact hzMin_le ⟨hz, hle⟩
    · exact le_trans hzMin_K.2 (le_of_lt (not_le.mp hle))
  -- By Demailly II.4.19 / minimum principle, `φ` is constant on `C`, so `C ⊆ K` is compact!
  obtain ⟨c, hc⟩ := D.irredCurve_re_min_const (isOpen_rightHalfPlanePow m) hC hφ_holo
    ⟨zMin, hzMin_K.1, hglob_min⟩
  have hCK : C ⊆ K := fun z hz => ⟨hz, by rw [hc z hz, ← hc z0 hz0]⟩
  have hC_comp : IsCompact C := hK_comp.of_isClosed_subset hC_closed hCK
  have hC_fin : C.Finite := D.compact_analytic_finite (isOpen_rightHalfPlanePow m)
    (D.irredCurve_isAnalytic hC) hC_comp
  exact D.irredCurve_uncountable hC hC_fin.countable

/-! ### 2. Laplace Series Uniqueness via Weierstrass Polynomial Density on `[0, 1]` -/

/-- **Section V.A (Laplace Uniqueness via Polynomial Density on `[0, 1]`):**
For any finite-base geometric rate family `λ (r, n) = base r * Q ^ n` (`Q > 1`, `base r > 0`)
and complex coefficients `c : Fin m × ℤ → ℂ` with `∑_{r, n} ‖c (r, n)‖ e^{-λ (r, n)} < ∞`,
if `∑'_{r, n} c (r, n) e^{-λ (r, n) t} = 0` for all `t ≥ 1` (in particular all `t > 0`),
then for every rate `μ > 0`, the finite combined coefficient over `{(r, n) | λ (r, n) = μ}`
vanishes. -/
theorem laplace_geometric_uniqueness {m : ℕ} {Q : ℝ} (hQ : 1 < Q)
    {base : Fin m → ℝ} (hbase : ∀ r, 0 < base r)
    {c : Fin m × ℤ → ℂ}
    (hsumm : Summable (fun rn : Fin m × ℤ => ‖c rn‖ * Real.exp (-(base rn.1 * Q ^ rn.2))))
    (hvanish : ∀ t : ℝ, 1 ≤ t →
      ∑' rn : Fin m × ℤ, c rn * Complex.exp (-(base rn.1 * Q ^ rn.2 * t : ℝ)) = 0)
    (μ : ℝ) (hμ : 0 < μ) :
    ∑' rn : Fin m × ℤ, (if base rn.1 * Q ^ rn.2 = μ then c rn else 0) = 0 := by
  let lam : Fin m × ℤ → ℝ := fun rn => base rn.1 * Q ^ rn.2
  have hlam_pos : ∀ rn, 0 < lam rn := fun rn => mul_pos (hbase rn.1) (zpow_pos (by linarith) rn.2)
  let x : Fin m × ℤ → ℝ := fun rn => Real.exp (-lam rn)
  have hx_mem : ∀ rn, x rn ∈ Set.Icc (0 : ℝ) 1 := fun rn =>
    ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (by linarith [hlam_pos rn])⟩
  let a : Fin m × ℤ → ℂ := fun rn => c rn * (x rn : ℂ)
  have ha_summ_norm : Summable (fun rn => ‖a rn‖) := by
    refine hsumm.congr fun rn => ?_
    simp only [a, x, lam, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have ha_summ : Summable a := Summable.of_norm ha_summ_norm
  -- Step 1: For every `k : ℕ`, `∑' rn, a rn * (x rn)^k = 0` (by evaluating `hvanish` at `t = k + 1`).
  have hpow_zero : ∀ k : ℕ, ∑' rn, a rn * ((x rn) ^ k : ℂ) = 0 := by
    intro k
    have h1 := hvanish ((k : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    convert h1 using 1
    congr 1; ext rn
    simp only [a, x, lam, mul_assoc]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      Complex.ofReal_exp]
    congr 1
    push_cast; ring
  -- Step 2: By linearity, `∑' rn, a rn * P.eval (x rn) = 0` for every real polynomial `P`.
  have hpoly_zero : ∀ P : Polynomial ℝ, ∑' rn, a rn * Complex.ofReal (P.eval (x rn)) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      have hsp : Summable (fun rn => a rn * Complex.ofReal (p.eval (x rn))) := by
        obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn p.continuous.continuousOn
        refine Summable.of_norm_bounded (g := fun rn => ‖a rn‖ * Mp) (ha_summ_norm.mul_right Mp) fun rn => ?_
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (hMp (x rn) (hx_mem rn)) (norm_nonneg _)
      have hsq : Summable (fun rn => a rn * Complex.ofReal (q.eval (x rn))) := by
        obtain ⟨Mq, hMq⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn q.continuous.continuousOn
        refine Summable.of_norm_bounded (g := fun rn => ‖a rn‖ * Mq) (ha_summ_norm.mul_right Mq) fun rn => ?_
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (hMq (x rn) (hx_mem rn)) (norm_nonneg _)
      have hrew : (fun rn => a rn * Complex.ofReal ((p + q).eval (x rn))) =
          fun rn => a rn * Complex.ofReal (p.eval (x rn)) + a rn * Complex.ofReal (q.eval (x rn)) := by
        ext rn; simp [mul_add]
      rw [hrew, hsp.tsum_add hsq, hp, hq, add_zero]
    | monomial k r =>
      have hrew : (fun rn => a rn * Complex.ofReal ((Polynomial.monomial k r).eval (x rn))) =
          fun rn => (r : ℂ) * (a rn * ((x rn) ^ k : ℂ)) := by
        ext rn; simp; ring
      rw [hrew, tsum_mul_left, hpow_zero k, mul_zero]
  -- Step 3: `x_* = exp(-μ)` is isolated from all `x rn ≠ x_*` because for each `r : Fin m`,
  -- `n ↦ base r * Q ^ n` is strictly increasing and unbounded in both directions!
  let xStar : ℝ := Real.exp (-μ)
  have hxStar_mem : xStar ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (by linarith)⟩
  have hisol : ∃ δ : ℝ, 0 < δ ∧ ∀ rn, x rn ≠ xStar → δ ≤ |x rn - xStar| := by
    -- For each `r : Fin m`, there is at most one `n` with `lam (r, n) = μ`, and all other
    -- `lam (r, n)` are separated from `μ` by a positive gap `δ_r > 0`.
    have hgap_r : ∀ r : Fin m, ∃ δr : ℝ, 0 < δr ∧ ∀ n : ℤ, x (r, n) ≠ xStar → δr ≤ |x (r, n) - xStar| := by
      intro r
      let n0 : ℤ := ⌊Real.log (μ / base r) / Real.log Q⌋
      -- For `n ≤ n0`, `base r * Q^n ≤ μ`; for `n ≥ n0 + 1`, `base r * Q^n > μ`.
      -- Hence the closest `x (r, n) ≠ xStar` must occur among `n ∈ {n0 - 1, n0, n0 + 1}`!
      let cand : Finset ℤ := {n0 - 1, n0, n0 + 1}
      let diffs : Finset ℝ := (cand.filter fun n => x (r, n) ≠ xStar).image (fun n => |x (r, n) - xStar|)
      -- Actually, even simpler: just take `δr = min (|x (r, n0 - 1) - xStar|) ...` using `n0`!
      have hlogQ : 0 < Real.log Q := Real.log_pos hQ
      have hmono : StrictMono (fun n : ℤ => base r * Q ^ n) := fun a b hab =>
        mul_lt_mul_of_pos_left (zpow_lt_zpow_right₀ hQ hab) (hbase r)
      have hle_n0 : base r * Q ^ n0 ≤ μ := by
        have h1 : (n0 : ℝ) ≤ Real.log (μ / base r) / Real.log Q := Int.floor_le _
        have h2 : (n0 : ℝ) * Real.log Q ≤ Real.log (μ / base r) := (le_div_iff₀ hlogQ).mp h1
        have h3 := Real.exp_le_exp.mpr h2
        rw [Real.exp_log (div_pos hμ (hbase r))] at h3
        have h4 : Real.exp ((n0 : ℝ) * Real.log Q) = Q ^ n0 := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by linarith : 0 < Q), Real.rpow_intCast]
        rw [h4, le_div_iff₀ (hbase r), mul_comm] at h3
        exact h3
      have hgt_n0p1 : μ < base r * Q ^ (n0 + 1) := by
        have h1 : Real.log (μ / base r) / Real.log Q < (n0 : ℝ) + 1 := Int.lt_floor_add_one _
        have h2 : Real.log (μ / base r) < ((n0 + 1 : ℤ) : ℝ) * Real.log Q := by
          push_cast; exact (div_lt_iff₀ hlogQ).mp h1
        have h3 := Real.exp_lt_exp.mpr h2
        rw [Real.exp_log (div_pos hμ (hbase r))] at h3
        have h4 : Real.exp (((n0 + 1 : ℤ) : ℝ) * Real.log Q) = Q ^ (n0 + 1) := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by linarith : 0 < Q), Real.rpow_intCast]
        rw [h4, div_lt_iff₀ (hbase r), mul_comm] at h3
        exact h3
      have hx_anti : StrictAnti (fun n : ℤ => x (r, n)) := fun a b hab =>
        Real.exp_lt_exp.mpr (neg_lt_neg (hmono hab))
      let d1 : ℝ := if base r * Q ^ n0 = μ then x (r, n0 - 1) - xStar else x (r, n0) - xStar
      let d2 : ℝ := xStar - x (r, n0 + 1)
      have hd1 : 0 < d1 := by
        dsimp [d1]
        split_ifs with heq
        · have hlt : base r * Q ^ (n0 - 1) < μ := heq ▸ hmono (by omega : n0 - 1 < n0)
          exact sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hlt))
        · have hlt : base r * Q ^ n0 < μ := lt_of_le_of_ne hle_n0 heq
          exact sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hlt))
      have hd2 : 0 < d2 := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hgt_n0p1))
      refine ⟨min d1 d2, lt_min hd1 hd2, fun n hne => ?_⟩
      by_cases hge : n0 + 1 ≤ n
      · have hle_x : x (r, n) ≤ x (r, n0 + 1) := hx_anti.antitone hge
        have hneg : x (r, n) - xStar ≤ -d2 := by dsimp [d2]; linarith
        have := le_abs_self (xStar - x (r, n))
        rw [abs_sub_comm] at this
        exact (min_le_right d1 d2).trans (by linarith)
      · have hle_n : n ≤ n0 := by omega
        by_cases heq : base r * Q ^ n0 = μ
        · have hn_lt : n ≤ n0 - 1 := by
            by_contra hnot
            have : n = n0 := by omega
            subst this
            exact hne (by simp [x, lam, xStar, heq])
          have hge_x : x (r, n0 - 1) ≤ x (r, n) := hx_anti.antitone hn_lt
          have hd1_eq : d1 = x (r, n0 - 1) - xStar := by simp [d1, heq]
          exact (min_le_left d1 d2).trans (by rw [hd1_eq]; linarith [le_abs_self (x (r, n) - xStar)])
        · have hge_x : x (r, n0) ≤ x (r, n) := hx_anti.antitone hle_n
          have hd1_eq : d1 = x (r, n0) - xStar := by simp [d1, heq]
          exact (min_le_left d1 d2).trans (by rw [hd1_eq]; linarith [le_abs_self (x (r, n) - xStar)])
    choose δr hδr_pos hδr_le using hgap_r
    by_cases hm0 : m = 0
    · exact ⟨1, one_pos, fun rn => Fin.elim0 (hm0 ▸ rn.1)⟩
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let δ := (Finset.univ : Finset (Fin m)).inf' hne δr
      refine ⟨δ, (Finset.lt_inf'_iff hne).mpr fun r _ => hδr_pos r, fun rn hne_x => ?_⟩
      exact (Finset.inf'_le δr (Finset.mem_univ rn.1)).trans (hδr_le rn.1 rn.2 hne_x)
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := hisol
  -- Step 4: Construct continuous tent function `φ : C([0, 1], ℝ)` with `φ(xStar) = 1`
  -- and `φ(y) = 0` for `|y - xStar| ≥ δ`.
  let φ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun y => max 0 (1 - |(y : ℝ) - xStar| / δ), by fun_prop⟩
  have hφ_at_x : ∀ rn, φ ⟨x rn, hx_mem rn⟩ = if lam rn = μ then 1 else 0 := by
    intro rn
    split_ifs with heq
    · have hx_eq : x rn = xStar := by simp [x, xStar, heq]
      simp [φ, hx_eq]
    · have hx_ne : x rn ≠ xStar := fun h => heq (by
        have := Real.exp_injective h; linarith)
      have hsep := hδ_sep rn hx_ne
      have hge1 : 1 ≤ |x rn - xStar| / δ := (one_le_div hδ_pos).mpr hsep
      simp [φ, max_eq_left (by linarith : 1 - |x rn - xStar| / δ ≤ 0)]
  -- Step 5: Approximate `φ` by polynomials on `[0, 1]` via Weierstrass theorem!
  have hsum_zero : ∑' rn, a rn * (φ ⟨x rn, hx_mem rn⟩ : ℂ) = 0 := by
    by_contra hne
    have hpos : 0 < ‖∑' rn, a rn * (φ ⟨x rn, hx_mem rn⟩ : ℂ)‖ := norm_pos_iff.mpr hne
    let S : ℝ := ∑' rn, ‖a rn‖
    have hS_nn : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
    let ε : ℝ := ‖∑' rn, a rn * (φ ⟨x rn, hx_mem rn⟩ : ℂ)‖ / (2 * (S + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (0 : ℝ) 1 φ ε hε
    have hP_bound : ∀ y : Set.Icc (0 : ℝ) 1, |φ y - P.eval (y : ℝ)| < ε := by
      intro y
      have h1 := ContinuousMap.norm_coe_le_norm (φ - P.toContinuousMapOn (Set.Icc 0 1)) y
      rw [norm_sub_rev] at hP
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt h1 hP
    have hsφ : Summable (fun rn => a rn * (φ ⟨x rn, hx_mem rn⟩ : ℂ)) := by
      refine Summable.of_norm_bounded (g := fun rn => ‖a rn‖) ha_summ_norm fun rn => ?_
      rw [hφ_at_x rn]; split_ifs <;> simp
    have hsP : Summable (fun rn => a rn * Complex.ofReal (P.eval (x rn))) := by
      obtain ⟨MP, hMP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn P.continuous.continuousOn
      refine Summable.of_norm_bounded (g := fun rn => ‖a rn‖ * MP) (ha_summ_norm.mul_right MP) fun rn => ?_
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hMP (x rn) (hx_mem rn)) (norm_nonneg _)
    have hdiff_eq : ∑' rn, a rn * (φ ⟨x rn, hx_mem rn⟩ : ℂ) =
        ∑' rn, a rn * ((φ ⟨x rn, hx_mem rn⟩ - P.eval (x rn) : ℝ) : ℂ) := by
      have hsub := hsφ.tsum_sub hsP
      rw [hpoly_zero P, sub_zero] at hsub
      rw [← hsub]
      congr 1; ext rn; simp only [Complex.ofReal_sub]; ring
    have hnorm_le : ‖∑' rn, a rn * (φ ⟨x rn, hx_mem rn⟩ : ℂ)‖ ≤ ε * S := by
      rw [hdiff_eq]
      have hsumm_d : Summable (fun rn => ‖a rn * ((φ ⟨x rn, hx_mem rn⟩ - P.eval (x rn) : ℝ) : ℂ)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun rn => ?_) (ha_summ_norm.mul_left ε)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_of_lt (hP_bound ⟨x rn, hx_mem rn⟩)) (norm_nonneg _)
      calc ‖∑' rn, a rn * ((φ ⟨x rn, hx_mem rn⟩ - P.eval (x rn) : ℝ) : ℂ)‖
          ≤ ∑' rn, ‖a rn * ((φ ⟨x rn, hx_mem rn⟩ - P.eval (x rn) : ℝ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm hsumm_d
        _ ≤ ∑' rn, ε * ‖a rn‖ :=
            Summable.tsum_le_tsum (fun rn => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
              exact mul_le_mul_of_nonneg_right (le_of_lt (hP_bound ⟨x rn, hx_mem rn⟩)) (norm_nonneg _))
              hsumm_d (ha_summ_norm.mul_left ε)
        _ = ε * S := tsum_mul_left
    have hlt : ε * S < ‖∑' rn, a rn * (φ ⟨x rn, hx_mem rn⟩ : ℂ)‖ := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  -- Step 6: Factor out the nonzero scalar `xStar = exp(-μ)` from `a rn = c rn * xStar` when `lam rn = μ`!
  have hfact : ∑' rn, a rn * (φ ⟨x rn, hx_mem rn⟩ : ℂ) =
      (xStar : ℂ) * ∑' rn, (if lam rn = μ then c rn else 0) := by
    rw [← tsum_mul_left]
    congr 1; ext rn
    rw [hφ_at_x rn]
    split_ifs with heq
    · simp [a, x, xStar, heq, mul_comm]
    · simp
  rw [hfact] at hsum_zero
  have hxStar_ne : (xStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos (-μ)).ne'
  exact (mul_eq_zero.mp hsum_zero).resolve_left hxStar_ne

/-! ### 3. Monic Polynomial Derivative Reduction and Isolated-Fiber Contradiction (Section V.B) -/

/-- **Monic Polynomial Derivative Reduction (Section V.B):**
If a monic polynomial `P(D) = D^d + ∑_{k<d} c_k D^k` (`d ≥ 1`) with coefficients depending on
`ζ ∈ U` vanishes identically along `ζ ↦ D(ζ)`, then there exists `k < d` such that
`(∂_D^k P)(ζ, D(ζ)) = 0` for all `ζ ∈ U`, while `(∂_D^{k+1} P)(ζ, D(ζ))` is NOT identically zero
on `U`. -/
theorem monic_poly_min_vanishing_deriv {α : Type*} {U : Set α} (hU : U.Nonempty)
    {d : ℕ} (_hd : 1 ≤ d) (coeff : Fin d → α → ℂ) (Dval : α → ℂ)
    (hvan : ∀ ζ ∈ U, (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (coeff j ζ) * Polynomial.X ^ j.val).eval (Dval ζ) = 0) :
    ∃ k < d,
      (∀ ζ ∈ U, (Polynomial.derivative^[k] (Polynomial.X ^ d +
        ∑ j : Fin d, Polynomial.C (coeff j ζ) * Polynomial.X ^ j.val)).eval (Dval ζ) = 0) ∧
      (∃ ζ ∈ U, (Polynomial.derivative^[k + 1] (Polynomial.X ^ d +
        ∑ j : Fin d, Polynomial.C (coeff j ζ) * Polynomial.X ^ j.val)).eval (Dval ζ) ≠ 0) := by
  let poly : α → Polynomial ℂ := fun ζ =>
    Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (coeff j ζ) * Polynomial.X ^ j.val
  have hmonic : ∀ ζ, (poly ζ).Monic ∧ (poly ζ).natDegree = d := by
    intro ζ
    have hdeg_sum : (∑ j : Fin d, Polynomial.C (coeff j ζ) * Polynomial.X ^ j.val).degree < (d : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun j _ => ?_
      calc (Polynomial.C (coeff j ζ) * Polynomial.X ^ j.val).degree
          ≤ (Polynomial.C (coeff j ζ)).degree + (Polynomial.X ^ j.val).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (j.val : WithBot ℕ) := by
            have hdegX : (Polynomial.X ^ j.val : Polynomial ℂ).degree = (j.val : WithBot ℕ) :=
              Polynomial.degree_X_pow j.val
            rw [hdegX]
            exact add_le_add (Polynomial.degree_C_le (a := coeff j ζ)) le_rfl
        _ = (j.val : WithBot ℕ) := zero_add _
        _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr j.isLt
    have hdeg_Xd : (Polynomial.X ^ d : Polynomial ℂ).degree = (d : WithBot ℕ) := Polynomial.degree_X_pow d
    have hmonic_Xd : (Polynomial.X ^ d : Polynomial ℂ).Monic := Polynomial.monic_X_pow d
    have hmon : (poly ζ).Monic := hmonic_Xd.add_of_left (hdeg_sum.trans_eq hdeg_Xd.symm)
    have hdeg : (poly ζ).natDegree = d := by
      have h1 : (poly ζ).degree = (d : WithBot ℕ) := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt (hdeg_sum.trans_eq hdeg_Xd.symm), hdeg_Xd]
      exact Polynomial.natDegree_eq_of_degree_eq_some h1
    exact ⟨hmon, hdeg⟩
  -- At `k = d`, `derivative^[d] (poly ζ) = C (d!) ≠ 0`!
  have hd_nonzero : ∀ ζ ∈ U, (Polynomial.derivative^[d] (poly ζ)).eval (Dval ζ) ≠ 0 := by
    intro ζ _
    -- Use `coeff_iterate_derivative`: `(derivative^[d] p).eval x = d! * p.coeff d = d!`
    have hconst : Polynomial.derivative^[d] (poly ζ) = Polynomial.C ((Nat.factorial d : ℂ) * (poly ζ).coeff d) := by
      ext n
      rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C]
      split_ifs with hn
      · subst hn; simp [Nat.descFactorial_self]
      · have hgt : (poly ζ).natDegree < n + d := by have := (hmonic ζ).2; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, smul_zero]
    have hcoeff : (poly ζ).coeff d = 1 := by
      rw [← (hmonic ζ).2]; exact (hmonic ζ).1.coeff_natDegree
    rw [hconst, Polynomial.eval_C, hcoeff, mul_one]
    exact_mod_cast (Nat.factorial_pos d).ne'
  -- Let `m` be the smallest `m ≤ d` such that `∃ ζ ∈ U, (derivative^[m] (poly ζ)).eval (Dval ζ) ≠ 0`.
  have hex : ∃ m : ℕ, ∃ ζ ∈ U, (Polynomial.derivative^[m] (poly ζ)).eval (Dval ζ) ≠ 0 := by
    obtain ⟨ζ0, hζ0⟩ := hU
    exact ⟨d, ζ0, hζ0, hd_nonzero ζ0 hζ0⟩
  classical
  let m := Nat.find hex
  have hm_spec : ∃ ζ ∈ U, (Polynomial.derivative^[m] (poly ζ)).eval (Dval ζ) ≠ 0 := Nat.find_spec hex
  have hm_le : m ≤ d := Nat.find_min' hex (let ⟨ζ0, hζ0⟩ := hU; ⟨ζ0, hζ0, hd_nonzero ζ0 hζ0⟩)
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_spec
    obtain ⟨ζ, hζ, hne⟩ := hm_spec
    exact hne (by simpa [poly] using hvan ζ hζ)
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · intro ζ hζ
    by_contra hne
    exact Nat.find_min hex (by omega : m - 1 < m) ⟨ζ, hζ, hne⟩
  · have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq]; exact hm_spec

open Classical in
/-- **Section V.B (Core Algebraic Contradiction — Isolated Fibers Preclude Constant `B`):**
If `I : Finset (Fin s)` is nonempty, `r : Fin s → ℝ` has `r i > 0` for `i ∈ I`, `d > 0`,
`Q = exp d > 1`, `a : ℂ` is nonzero, and `b' : Fin s → ℂ`, then the extracted rate-group
sums over `[1, Q)` CANNOT all vanish simultaneously!
Indeed summing over all distinct rates in `[1, Q)` yields `a * ∑_{i ∈ I} r_i ≠ 0`. -/
theorem isolated_fibers_rate_sum_contradiction {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) {I : Finset (Fin s)} (hI : I.Nonempty)
    {r : Fin s → ℝ} (hr : ∀ i ∈ I, 0 < r i)
    {a : ℂ} (ha : a ≠ 0) (b' : Fin s → ℂ)
    (hvan : ∀ μ : ℝ, 1 ≤ μ → μ < Real.exp d →
      ∑ i ∈ I, ∑ j : Fin s,
        (if ∃ n : ℤ, r i * Real.exp (M.potential i - M.potential j) * (Real.exp d) ^ n = μ
         then (r i : ℂ) * (a * (M.alphaWeight j : ℂ) + ∑ l : Fin s, (M.betaWeight j l : ℂ) * b' l)
         else 0) = 0) :
    False := by
  let Q := Real.exp d
  have hQ : 1 < Q := Real.one_lt_exp_iff.mpr hd
  -- Every `(i, j) ∈ I × Fin s` has a unique rate `ρ(i, j) ∈ [1, Q)` of the form
  -- `r i * exp(c_i - c_j) * Q ^ n`.
  let base : Fin s → Fin s → ℝ := fun i j => r i * Real.exp (M.potential i - M.potential j)
  have hbase_pos : ∀ i ∈ I, ∀ j : Fin s, 0 < base i j := fun i hi j =>
    mul_pos (hr i hi) (Real.exp_pos _)
  let nOf : Fin s → Fin s → ℤ := fun i j => -⌊Real.log (base i j) / d⌋
  let rateOf : Fin s → Fin s → ℝ := fun i j => base i j * Q ^ (nOf i j)
  have hrate_mem : ∀ i ∈ I, ∀ j : Fin s, 1 ≤ rateOf i j ∧ rateOf i j < Q := by
    intro i hi j
    have hb := hbase_pos i hi j
    have hlog : Real.log (rateOf i j) = Real.log (base i j) - (⌊Real.log (base i j) / d⌋ : ℝ) * d := by
      unfold rateOf nOf Q
      rw [Real.log_mul hb.ne' (zpow_pos (Real.exp_pos d) _).ne',
          ← Real.rpow_intCast, Real.log_rpow (Real.exp_pos d), Real.log_exp]
      push_cast; ring
    have hlo : 0 ≤ Real.log (rateOf i j) := by
      rw [hlog]; linarith [(le_div_iff₀ hd).mp (Int.floor_le (Real.log (base i j) / d))]
    have hhi : Real.log (rateOf i j) < d := by
      rw [hlog]; linarith [(div_lt_iff₀ hd).mp (Int.lt_floor_add_one (Real.log (base i j) / d))]
    have hpos_r : 0 < rateOf i j := mul_pos hb (zpow_pos (Real.exp_pos d) _)
    exact ⟨by rw [← Real.exp_zero, ← Real.exp_log hpos_r]; exact Real.exp_le_exp.mpr hlo,
           by rw [← Real.exp_log hpos_r]; exact Real.exp_lt_exp.mpr hhi⟩
  -- Uniqueness of `μ ∈ [1, Q)` for each `(i, j)`:
  have hrate_iff : ∀ i ∈ I, ∀ j : Fin s, ∀ μ : ℝ, 1 ≤ μ → μ < Q →
      ((∃ n : ℤ, base i j * Q ^ n = μ) ↔ rateOf i j = μ) := by
    intro i hi j μ hμ1 hμQ
    constructor
    · rintro ⟨n, rfl⟩
      -- Both `base i j * Q ^ n` and `base i j * Q ^ (nOf i j)` lie in `[1, Q)`, so `n = nOf i j`!
      have hr_mem := hrate_mem i hi j
      have hne : n = nOf i j := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hle : n + 1 ≤ nOf i j := by omega
          have hmul : base i j * Q ^ n * Q ≤ base i j * Q ^ (nOf i j) := by
            have : Q ^ n * Q = Q ^ (n + 1) := by rw [zpow_add_one₀ (by linarith : Q ≠ 0)]
            rw [mul_assoc, this]
            exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (le_of_lt hQ) hle) (le_of_lt (hbase_pos i hi j))
          have : Q ≤ base i j * Q ^ n * Q := by nlinarith
          linarith [hr_mem.2]
        · have hle : nOf i j + 1 ≤ n := by omega
          have hmul : rateOf i j * Q ≤ base i j * Q ^ n := by
            unfold rateOf
            have : Q ^ (nOf i j) * Q = Q ^ (nOf i j + 1) := by rw [zpow_add_one₀ (by linarith : Q ≠ 0)]
            rw [mul_assoc, this]
            exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (le_of_lt hQ) hle) (le_of_lt (hbase_pos i hi j))
          have : Q ≤ rateOf i j * Q := by nlinarith [hr_mem.1]
          linarith
      simp [rateOf, hne]
    · intro heq; exact ⟨nOf i j, heq⟩
  -- Sum `hvan` over the finite set `R = (I ×ˢ univ).image (fun p => rateOf p.1 p.2)`!
  let R : Finset ℝ := (I ×ˢ (Finset.univ : Finset (Fin s))).image fun p => rateOf p.1 p.2
  have hsum_R : ∑ μ ∈ R, ∑ i ∈ I, ∑ j : Fin s,
      (if rateOf i j = μ
       then (r i : ℂ) * (a * (M.alphaWeight j : ℂ) + ∑ l : Fin s, (M.betaWeight j l : ℂ) * b' l)
       else 0) = 0 := by
    refine Finset.sum_eq_zero fun μ hμR => ?_
    obtain ⟨⟨i0, j0⟩, hp, rfl⟩ := Finset.mem_image.mp hμR
    have hi0 : i0 ∈ I := (Finset.mem_product.mp hp).1
    obtain ⟨hμ1, hμQ⟩ := hrate_mem i0 hi0 j0
    have h0 := hvan (rateOf i0 j0) hμ1 hμQ
    rw [← h0]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    congr 1; exact propext (hrate_iff i hi j _ hμ1 hμQ).symm
  -- Swap sums: each `(i, j)` hits exactly one `μ ∈ R`!
  have hswap : ∑ μ ∈ R, ∑ i ∈ I, ∑ j : Fin s,
      (if rateOf i j = μ
       then (r i : ℂ) * (a * (M.alphaWeight j : ℂ) + ∑ l : Fin s, (M.betaWeight j l : ℂ) * b' l)
       else 0) =
      ∑ i ∈ I, (r i : ℂ) * ∑ j : Fin s,
        (a * (M.alphaWeight j : ℂ) + ∑ l : Fin s, (M.betaWeight j l : ℂ) * b' l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmem : rateOf i j ∈ R := Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩, rfl⟩
    simp [Finset.sum_ite_eq, hmem]
  -- Evaluate the inner sum using `∑_j α_j = 1` and `∑_j β_{j, l} = 0`!
  have hinner : ∑ j : Fin s, (a * (M.alphaWeight j : ℂ) + ∑ l : Fin s, (M.betaWeight j l : ℂ) * b' l) = a := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hα : ∑ j : Fin s, (M.alphaWeight j : ℂ) = 1 := by exact_mod_cast M.sum_alphaWeight
    have hβ : ∑ j : Fin s, ∑ l : Fin s, (M.betaWeight j l : ℂ) * b' l = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.sum_mul]
      have h0 : ∑ j : Fin s, (M.betaWeight j l : ℂ) = 0 := by exact_mod_cast M.sum_betaWeight l
      rw [h0, zero_mul]
    rw [hα, hβ, mul_one, add_zero]
  rw [hswap] at hsum_R
  simp_rw [hinner, ← Finset.sum_mul] at hsum_R
  have hsum_r_pos : (0 : ℝ) < ∑ i ∈ I, r i := Finset.sum_pos hr hI
  have hsum_r_ne : (∑ i ∈ I, (r i : ℂ)) ≠ 0 := by
    have : (∑ i ∈ I, (r i : ℂ)) = ((∑ i ∈ I, r i : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Complex.ofReal_ne_zero.mpr hsum_r_pos.ne'
  exact mul_ne_zero hsum_r_ne ha hsum_R

end InfoTheory.PaperProofs.MarkovLz78Oscillations
