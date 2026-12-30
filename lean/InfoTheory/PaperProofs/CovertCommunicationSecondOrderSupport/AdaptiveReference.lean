import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorFunction
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceCDF
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FiniteBerryEsseen

/-! Evaluation of the sparse-product reference positive-part integral
`∑ z, max (λ * N(z) - r * G_w(z)) 0` in terms of `floorTVH` and `floorMDH`
uniformly over both bounded-shift and shrinking-shift TV regimes. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z : Type*} [Fintype Z]

/-- Exact finite identity expressing `∑ z, max (λ N(z) - r G(z)) 0` via the strict CDFs
of the reference log-likelihood under `N` and `G`. -/
theorem reference_posPart_eq_cdf (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (n w : ℕ) (hsmall : ∀ z, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z| ≤ 1 / 2)
    {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    let N := iidDist Q₀ n
    let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hsmall) n
    let score (z : Fin n → Z) := ∑ j, Real.log (1 + referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z j))
    (∑ z, max (lam * N.pmf z - r * G.pmf z) 0) =
      lam * scoreCDFLeft N score (Real.log (lam / r)) -
      r * scoreCDFLeft G score (Real.log (lam / r)) := by
  intro N G score
  have hratio (z : Fin n → Z) : G.pmf z = N.pmf z * Real.exp (score z) := by
    have hlog := referenceLogLikelihood_eq Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hsmall z
    have hNpos : 0 < N.pmf z := by
      unfold N iidDist; dsimp only
      exact Finset.prod_pos fun j _ => hQ₀ (z j)
    have hGpos : 0 < G.pmf z := by
      unfold G iidDist referenceMarginal; dsimp only
      refine Finset.prod_pos fun j _ => ?_
      have hs := (abs_le.mp (hsmall (z j))).1
      exact mul_pos (hQ₀ (z j)) (by linarith)
    have hexp : Real.exp (score z) = G.pmf z / N.pmf z := by
      unfold score
      rw [← hlog, Real.exp_log (div_pos hGpos hNpos)]
    rw [hexp, mul_div_cancel₀ _ hNpos.ne']
  have hterm (z : Fin n → Z) :
      max (lam * N.pmf z - r * G.pmf z) 0 =
        if score z < Real.log (lam / r) then lam * N.pmf z - r * G.pmf z else 0 := by
    have hNpos : 0 < N.pmf z := by
      unfold N iidDist; dsimp only
      exact Finset.prod_pos fun j _ => hQ₀ (z j)
    by_cases hlt : score z < Real.log (lam / r)
    · rw [if_pos hlt, max_eq_left]
      have he : Real.exp (score z) < lam / r := by
        simpa [Real.exp_log (div_pos hlam hr)] using Real.exp_lt_exp.mpr hlt
      have hmul : r * Real.exp (score z) < lam := (lt_div_iff₀' hr).mp he
      rw [hratio z]
      nlinarith
    · rw [if_neg hlt, max_eq_right]
      have hge : lam / r ≤ Real.exp (score z) := by
        simpa [Real.exp_log (div_pos hlam hr)] using Real.exp_le_exp.mpr (le_of_not_gt hlt)
      have hmul : lam ≤ r * Real.exp (score z) := (div_le_iff₀' hr).mp hge
      rw [hratio z]
      nlinarith
  simp_rw [hterm]
  unfold scoreCDFLeft
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-- Uniform reference positive-part bound for TV (`λ = 1`), valid for any `0 < s ≤ R`
(including shrinking `s ↓ 0`) and `r ∈ [rmin, 1]`. -/
theorem reference_posPart_tv_uniform (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (hne : Q₁ ≠ Q₀) {R rmin : ℝ} (hR : 0 < R) (hrmin : 0 < rmin) (hrmin1 : rmin ≤ 1) :
    let χ := chiSqDivergence Q₁ Q₀
    ∃ C > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ N₀, ∀ w : ℕ, 0 < w →
      let s := (w : ℝ) * Real.sqrt χ / Real.sqrt n
      s ≤ R →
      ∃ hs : ∀ z, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z| ≤ 1 / 2,
        let N := iidDist Q₀ n
        let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs) n
        ∀ r : ℝ, rmin ≤ r → r ≤ 1 →
          ∑ z, max (N.pmf z - r * G.pmf z) 0 ≤ floorTVH s r + C / Real.sqrt n := by
  intro χ
  have hχ : 0 < χ := chi_pos_of_ne Q₁ Q₀ hQ₀ hne
  let U := R ^ 2 / 2 + |Real.log rmin|
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨K, hK, N₀, hN₀, hCDF⟩ := referenceCDF_uniform petrov_berryEsseen_finite Q₀
    (fun _ : Unit => Q₁) hQ₀ hR hU
  refine ⟨2 * K, by positivity, N₀, hN₀, ?_⟩
  intro n hn w hw s hsR
  have hn_pos : 0 < n := hN₀.trans_le hn
  have hrad : referenceRadius Q₀ (fun _ : Unit => Q₁) n (fun _ => w) = s := by
    have hb := referenceRadius_binary Q₀ Q₁ hQ₀ n w
    have heq : referenceRadius Q₀ (fun _ : Unit => Q₁) n (fun _ => w) =
        referenceRadius Q₀ (fun _ : Fin 1 => Q₁) n (fun _ => w) := by
      simp [referenceRadius, referenceScore]
    rw [heq, hb, Real.sqrt_div hχ.le]
    unfold s χ; ring
  have hs_pos : 0 < s := by
    unfold s; positivity
  obtain ⟨hsmall, hbound⟩ := hCDF n hn (fun _ => w) (hrad.symm ▸ hs_pos) (hrad.symm ▸ hsR)
  refine ⟨hsmall, fun r hr0 hr1 => ?_⟩
  have hr_pos : 0 < r := hrmin.trans_le hr0
  let t := floorTVThresh s r
  have hts : s * t - s ^ 2 / 2 = Real.log (1 / r) := by
    unfold t floorTVThresh
    rw [one_div, Real.log_inv]
    field_simp [hs_pos.ne']
    ring
  have hUu : |t| * s ≤ U := by
    have heq : t * s = s ^ 2 / 2 - Real.log r := by
      unfold t floorTVThresh; field_simp [hs_pos.ne']
    rw [← abs_of_pos hs_pos, ← abs_mul, heq]
    have hlog : |Real.log r| ≤ |Real.log rmin| := by
      rw [abs_of_nonpos (Real.log_nonpos hr_pos.le hr1),
        abs_of_nonpos (Real.log_nonpos hrmin.le hrmin1)]
      exact neg_le_neg (Real.log_le_log hrmin hr0)
    have hs2 : s ^ 2 / 2 ≤ R ^ 2 / 2 := by
      nlinarith [pow_le_pow_left₀ hs_pos.le hsR 2]
    calc
      |s ^ 2 / 2 - Real.log r| ≤ |s ^ 2 / 2| + |Real.log r| := abs_sub _ _
      _ = s ^ 2 / 2 + |Real.log r| := by rw [abs_of_nonneg (by positivity)]
      _ ≤ R ^ 2 / 2 + |Real.log rmin| := add_le_add hs2 hlog
  have hc := hbound t (by rw [hrad]; exact hUu)
  rw [hrad, hts] at hc
  have hpe := reference_posPart_eq_cdf Q₀ Q₁ hQ₀ n w hsmall zero_lt_one hr_pos
  simp only [one_mul] at hpe
  rw [hpe]
  have hH : floorTVH s r = stdNormalCDF t - r * stdNormalCDF (t - s) := by
    simp [floorTVH, hs_pos.ne', t]
  rw [hH]
  have h1 := (abs_le.mp hc.2.1).2
  have h2 := (abs_le.mp hc.2.2.2).1
  have hrK : r * (K / Real.sqrt n) ≤ K / Real.sqrt n :=
    mul_le_of_le_one_left (by positivity) hr1
  rw [mul_div_assoc 2 K]
  nlinarith [h1, h2, hrK, hr_pos]

/-- Uniform reference positive-part bound for MD (`λ = r * exp(s * t - s²/2)`),
valid for `0 < s ≤ R` and `r ∈ [rmin, 1]`. -/
theorem reference_posPart_md_uniform (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (hne : Q₁ ≠ Q₀) {α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    let χ := chiSqDivergence Q₁ Q₀
    let t := gaussQinv α
    ∃ C > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ N₀, ∀ w : ℕ, 0 < w →
      let s := (w : ℝ) * Real.sqrt χ / Real.sqrt n
      s ≤ R →
      ∃ hs : ∀ z, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z| ≤ 1 / 2,
        let N := iidDist Q₀ n
        let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs) n
        ∀ r : ℝ, 0 < r → r ≤ 1 →
          let lam := r * Real.exp (s * t - s ^ 2 / 2)
          (1 - α) * (1 - lam) + ∑ z, max (lam * N.pmf z - r * G.pmf z) 0 ≤
            floorMDH α s r + C / Real.sqrt n := by
  intro χ t
  have hχ : 0 < χ := chi_pos_of_ne Q₁ Q₀ hQ₀ hne
  let U := |t| * R
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨K, hK, N₀, hN₀, hCDF⟩ := referenceCDF_uniform petrov_berryEsseen_finite Q₀
    (fun _ : Unit => Q₁) hQ₀ hR hU
  let lamMax := Real.exp (|t| * R)
  refine ⟨(lamMax + 1) * K, by positivity, N₀, hN₀, ?_⟩
  intro n hn w hw s hsR
  have hn_pos : 0 < n := hN₀.trans_le hn
  have hrad : referenceRadius Q₀ (fun _ : Unit => Q₁) n (fun _ => w) = s := by
    have hb := referenceRadius_binary Q₀ Q₁ hQ₀ n w
    have heq : referenceRadius Q₀ (fun _ : Unit => Q₁) n (fun _ => w) =
        referenceRadius Q₀ (fun _ : Fin 1 => Q₁) n (fun _ => w) := by
      simp [referenceRadius, referenceScore]
    rw [heq, hb, Real.sqrt_div hχ.le]
    unfold s χ; ring
  have hs_pos : 0 < s := by unfold s; positivity
  obtain ⟨hsmall, hbound⟩ := hCDF n hn (fun _ => w) (hrad.symm ▸ hs_pos) (hrad.symm ▸ hsR)
  refine ⟨hsmall, ?_⟩
  intro N G r hr0 hr1 lam
  have hlam_pos : 0 < lam := mul_pos hr0 (Real.exp_pos _)
  have hlam_le : lam ≤ lamMax := by
    have hst : s * t - s ^ 2 / 2 ≤ |t| * R := by
      have h1 : s * t ≤ |t| * s := by
        calc
          s * t = t * s := mul_comm s t
          _ ≤ |t| * s := mul_le_mul_of_nonneg_right (le_abs_self t) hs_pos.le
      have h2 : |t| * s ≤ |t| * R := mul_le_mul_of_nonneg_left hsR (abs_nonneg t)
      linarith [sq_nonneg s]
    calc
      lam = r * Real.exp (s * t - s ^ 2 / 2) := rfl
      _ ≤ 1 * Real.exp (|t| * R) :=
        mul_le_mul hr1 (Real.exp_le_exp.mpr hst) (Real.exp_pos _).le zero_le_one
      _ = lamMax := one_mul _
  have hUu : |t| * s ≤ U := mul_le_mul_of_nonneg_left hsR (abs_nonneg t)
  have hc := hbound t (by rw [hrad]; exact hUu)
  rw [hrad] at hc
  have hlog : Real.log (lam / r) = s * t - s ^ 2 / 2 := by
    unfold lam
    rw [mul_div_cancel_left₀ _ hr0.ne', Real.log_exp]
  rw [← hlog] at hc
  have hpe := reference_posPart_eq_cdf Q₀ Q₁ hQ₀ n w hsmall hlam_pos hr0
  rw [hpe]
  have h1 := (abs_le.mp hc.2.1).2
  have h2 := (abs_le.mp hc.2.2.2).1
  have hcdf_t : stdNormalCDF t = 1 - α := gaussQinv_cdf hα0 hα1
  have hH : floorMDH α s r = (1 - α) * (1 - lam) + (lam * stdNormalCDF t - r * stdNormalCDF (t - s)) := by
    unfold floorMDH
    rw [hcdf_t]
    ring
  rw [hH]
  have hK_nonneg : 0 ≤ K / Real.sqrt n := by positivity
  have hsum_err : (lam + r) * (K / Real.sqrt n) ≤ (lamMax + 1) * K / Real.sqrt n := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (add_le_add hlam_le hr1) hK_nonneg
  nlinarith [h1, h2, hlam_pos, hr0, hsum_err]

end

open Lean in
run_cmd do
  for decl in [``reference_posPart_eq_cdf, ``reference_posPart_tv_uniform,
      ``reference_posPart_md_uniform] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
