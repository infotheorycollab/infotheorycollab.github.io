import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryComplexPgf
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.UnitDiskIdentity
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BernoulliDepartures
import Lean.Util.CollectAxioms

/-! The operational stationary PGF equation holds on the closed complex
bidisk once the arrival PGF and coordinate denominators are cleared. -/

open Metric Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The queue PGF with complex arguments. -/
def complexQueuePgf (π : PMF (ℕ × ℕ)) (x y : ℂ) : ℂ :=
  ∑' q, ((π q).toReal : ℂ) * x ^ q.1 * y ^ q.2

/-- The arrival PGF with complex argument. -/
def complexArrivalPgf (A : PMF ℕ) (x : ℂ) : ℂ :=
  complexPgf A id (fun _ => 1) x

/-- The exact stationary equation multiplied by the product of the two
arrival PGFs and the two coordinates. -/
def complexPgfResidual (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ) (x y : ℂ) : ℂ :=
  let U := y*(1-x)
  let V := x*(1-y)
  let φ := complexArrivalPgf A2 x * complexArrivalPgf A3 y
  let m : ℂ := (π (0,0)).toReal
  (x*y-φ*(x*y+(P.s2 : ℂ)*U+(P.s3 : ℂ)*V))*complexQueuePgf π x y -
    φ*(((P.c : ℂ)*U-(P.s3 : ℂ)*V)*(complexQueuePgf π x 0-m) +
      ((P.c : ℂ)*V-(P.s2 : ℂ)*U)*(complexQueuePgf π 0 y-m) -
      ((P.s2 : ℂ)*U+(P.s3 : ℂ)*V)*m)

private theorem positive_real_pgf (A : PMF ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < stationaryArrivalPGF A x := by
  have hp (n : ℕ) : 0 ≤ (A n).toReal*x^n := mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0.le _)
  have hsum := Summable.of_nonneg_of_le hp
    (fun n => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hx0.le hx1))
    (ENNReal.summable_toReal A.tsum_coe_ne_top)
  obtain ⟨n, hn⟩ := A.support_nonempty
  have hterm : 0 < (A n).toReal*x^n :=
    mul_pos (ENNReal.toReal_pos ((A.mem_support_iff n).mp hn) (A.apply_ne_top n)) (pow_pos hx0 _)
  exact hterm.trans_le (hsum.le_tsum n (fun i _ => hp i))

private theorem complex_queue_real (π : PMF (ℕ × ℕ)) (x y : ℝ) :
    complexQueuePgf π x y = (stationaryQueuePGF π x y : ℂ) := by
  simp only [complexQueuePgf, stationaryQueuePGF, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]

private theorem complex_arrival_real (A : PMF ℕ) (x : ℝ) :
    complexArrivalPgf A x = (stationaryArrivalPGF A x : ℂ) := by
  simp only [complexArrivalPgf, complexPgf, stationaryArrivalPGF, Complex.ofReal_tsum,
    Complex.ofReal_mul, Complex.ofReal_pow, id_eq, mul_one]

private theorem real_residual_zero (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (x y : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    complexPgfResidual P π A2 A3 x y = 0 := by
  have he := stationary_pgf_balance_from_access_bits P π A2 A3 hinv hx.1 hx.2.le hy.1 hy.2.le
  dsimp only [stationaryQueuePGFEquation] at he
  let φ := stationaryArrivalPGF A2 x*stationaryArrivalPGF A3 y
  have hφ : φ ≠ 0 :=
    (mul_pos (positive_real_pgf A2 x hx.1 hx.2.le) (positive_real_pgf A3 y hy.1 hy.2.le)).ne'
  have hU : (x*y)*(x⁻¹-1) = y*(1-x) := by
    field_simp [hx.1.ne']
  have hV : (x*y)*(y⁻¹-1) = x*(1-y) := by
    field_simp [hy.1.ne']
  let G := stationaryQueuePGF π x y
  let H2 := stationaryQueuePGF π x 0 - (π (0,0)).toReal
  let H3 := stationaryQueuePGF π 0 y - (π (0,0)).toReal
  let m := (π (0,0)).toReal
  have hm := congrArg ((x*y*φ)* ·) he
  change (x*y*φ)*((φ⁻¹-1-P.s2*(x⁻¹-1)-P.s3*(y⁻¹-1))*G) =
    (x*y*φ)*((P.c*(x⁻¹-1)-P.s3*(y⁻¹-1))*H2 +
      (P.c*(y⁻¹-1)-P.s2*(x⁻¹-1))*H3-(P.s2*(x⁻¹-1)+P.s3*(y⁻¹-1))*m) at hm
  have hr :
      (x*y-φ*(x*y+P.s2*(y*(1-x))+P.s3*(x*(1-y))))*G -
      φ*((P.c*(y*(1-x))-P.s3*(x*(1-y)))*H2 +
        (P.c*(x*(1-y))-P.s2*(y*(1-x)))*H3-(P.s2*(y*(1-x))+P.s3*(x*(1-y)))*m)=0 := by
    rw [← hU, ← hV]
    have hi : φ*φ⁻¹=1 := mul_inv_cancel₀ hφ
    linear_combination hm - x*y*G*hi
  simp only [complexPgfResidual, complex_queue_real,
    ← Complex.ofReal_zero, complex_arrival_real, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_add, ← Complex.ofReal_one]
  exact_mod_cast hr

private theorem complex_residual_reg_x (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (y : ℂ) (hy : ‖y‖ ≤ 1) :
    ContinuousOn (fun x => complexPgfResidual P π A2 A3 x y) (closedBall 0 1) ∧
      DifferentiableOn ℂ (fun x => complexPgfResidual P π A2 A3 x y) (ball 0 1) := by
  obtain ⟨hyc,hyd⟩ := complex_queue_pgfs (π := π) hy
  obtain ⟨h0c,h0d⟩ := complex_queue_pgfs (π := π) (y := 0) (by simp)
  have hφc : ContinuousOn (complexArrivalPgf A2) (closedBall 0 1) :=
    complex_pgf_continuousOn _ _ _ (by simp)
  have hφd : DifferentiableOn ℂ (complexArrivalPgf A2) (ball 0 1) :=
    complex_pgf_differentiableOn _ _ _ (by simp)
  change ContinuousOn (fun x => complexQueuePgf π x y) _ at hyc
  change DifferentiableOn ℂ (fun x => complexQueuePgf π x y) _ at hyd
  change ContinuousOn (fun x => complexQueuePgf π x 0) _ at h0c
  change DifferentiableOn ℂ (fun x => complexQueuePgf π x 0) _ at h0d
  constructor <;> unfold complexPgfResidual <;> dsimp only <;> fun_prop

private theorem complex_residual_reg_y (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (x : ℂ) (hx : ‖x‖ ≤ 1) :
    ContinuousOn (complexPgfResidual P π A2 A3 x) (closedBall 0 1) ∧
      DifferentiableOn ℂ (complexPgfResidual P π A2 A3 x) (ball 0 1) := by
  have hxw (q : ℕ × ℕ) : ‖x ^ q.1‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have h0w (q : ℕ × ℕ) : ‖(0 : ℂ)^q.1‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by simp)
  have hxc : ContinuousOn (complexQueuePgf π x) (closedBall 0 1) :=
    complex_pgf_continuousOn π Prod.snd _ hxw
  have hxd : DifferentiableOn ℂ (complexQueuePgf π x) (ball 0 1) :=
    complex_pgf_differentiableOn π Prod.snd _ hxw
  have h0c : ContinuousOn (complexQueuePgf π 0) (closedBall 0 1) :=
    complex_pgf_continuousOn π Prod.snd _ h0w
  have h0d : DifferentiableOn ℂ (complexQueuePgf π 0) (ball 0 1) :=
    complex_pgf_differentiableOn π Prod.snd _ h0w
  have hφc : ContinuousOn (complexArrivalPgf A3) (closedBall 0 1) :=
    complex_pgf_continuousOn _ _ _ (by simp)
  have hφd : DifferentiableOn ℂ (complexArrivalPgf A3) (ball 0 1) :=
    complex_pgf_differentiableOn _ _ _ (by simp)
  constructor <;> unfold complexPgfResidual <;> dsimp only <;> fun_prop

/-- Invariance of the actual access-bit model implies the cleared
functional equation on the full closed complex bidisk. -/
theorem aloha_stationary_complex_pgf (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    complexPgfResidual P π A2 A3 x y = 0 := by
  have hrealY (y : ℝ) (hyR : y ∈ Ioo (0 : ℝ) 1) :
      ∀ z : ℂ, ‖z‖ ≤ 1 → complexPgfResidual P π A2 A3 z y = 0 := by
    have hny : ‖(y : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hyR.1]
      exact hyR.2.le
    obtain ⟨hc,hd⟩ := complex_residual_reg_x P π A2 A3 y hny
    have he := unit_disk_eq_of_real hd (differentiableOn_const (0 : ℂ)) hc continuousOn_const
      (fun r hr => real_residual_zero P π A2 A3 hinv r y hr hyR)
    intro z hz
    exact he (show z ∈ closedBall (0 : ℂ) 1 by simpa only [mem_closedBall, dist_zero_right] using hz)
  obtain ⟨hc,hd⟩ := complex_residual_reg_y P π A2 A3 x hx
  have he := unit_disk_eq_of_real hd (differentiableOn_const (0 : ℂ)) hc continuousOn_const
    (fun r hr => hrealY r hr x hx)
  exact he (show y ∈ closedBall (0 : ℂ) 1 by simpa only [mem_closedBall, dist_zero_right] using hy)

open Lean Elab Command in
run_cmd do
  let n := ``aloha_stationary_complex_pgf
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
