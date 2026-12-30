import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FourFace
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingGap

/-! Four-input example. The optimum over real compositions switches between unique endpoint compositions at error one half. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def fourEndpoint (L x : ℝ) : Fin 4 → ℝ := ![x/2,x/2,L-x,0]

theorem fourDispersion {L : ℝ} {b : Fin 4 → ℝ} (hb : b ∈ fourFace L) (ε : ℝ) :
    gaussQinv (1-ε) * √(objective (fun i => trueRowVar (fourP none) (fourP (some i))) b) =
      (gaussQinv (1-ε)*√(b 0+b 1))*log 2 := by
  have hp := add_nonneg (hb.1 0) (hb.1 1)
  have hv : objective (fun i => trueRowVar (fourP none) (fourP (some i))) b =
      (b 0+b 1)*(log 2)^2 := by
    change (∑ i, b i • trueRowVar (fourP none) (fourP (some i))) = _
    simp only [fun i => (fourReceiver i).2]
    norm_num [Fin.sum_univ_succ]
    ring
  rw [hv,sqrt_mul hp,sqrt_sq (by positivity : 0 ≤ log 2),mul_assoc]

theorem fourSwitch {L ε : ℝ} (hL : 0 < L) (he : 0 < ε) (he' : ε < 1) :
    let q := gaussQinv (1-ε)
    (∀ x ∈ Set.Icc 0 L, fourEndpoint L x ∈ fourFace L ∧
      fourEndpoint L x 0 + fourEndpoint L x 1 = x) ∧
    (ε < 1/2 → ∀ b ∈ fourFace L, q*√(b 0+b 1) ≤ 0 ∧
      (q*√(b 0+b 1) = 0 ↔ b = fourEndpoint L 0)) ∧
    (1/2 < ε → 0 < q*√L ∧ ∀ b ∈ fourFace L, q*√(b 0+b 1) ≤ q*√L ∧
      (q*√(b 0+b 1) = q*√L ↔ b = fourEndpoint L L)) := by
  intro q
  have hz : stdNormalCDF 0 = 1 - stdNormalCDF 0 := by
    simpa only [neg_zero] using normalCDF_neg 0
  have hq : stdNormalCDF q = 1 - (1-ε) :=
    gaussQinv_cdf (by linarith) (by linarith)
  have hu {b : Fin 4 → ℝ} (hb : b ∈ fourFace L) :
      b = fourEndpoint L (b 0+b 1) := by
    obtain ⟨_,h,h',h''⟩ := hb
    funext i
    fin_cases i <;> norm_num [fourEndpoint] <;> linarith
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨hx,hx'⟩
    refine ⟨⟨?_,rfl,rfl,?_⟩,?_⟩
    · intro i
      fin_cases i <;> norm_num [fourEndpoint] <;> linarith
    · norm_num [fourEndpoint] <;> ring
    · norm_num [fourEndpoint] <;> ring
  · intro h b hb
    have hn : q < 0 := multiTesting_cdf_strict.lt_iff_lt.mp (by linarith)
    refine ⟨mul_nonpos_of_nonpos_of_nonneg hn.le (sqrt_nonneg _),?_⟩
    constructor
    · intro h0
      have h1 := (mul_eq_zero.mp h0).resolve_left hn.ne
      have h2 := sq_sqrt (add_nonneg (hb.1 0) (hb.1 1))
      rw [h1,zero_pow (by decide)] at h2
      exact (hu hb).trans (congrArg (fourEndpoint L) h2.symm)
    · rintro rfl
      simp [fourEndpoint]
  intro h
  have hp : 0 < q := multiTesting_cdf_strict.lt_iff_lt.mp (by linarith)
  refine ⟨by positivity,?_⟩
  intro b hb
  have hx : b 0+b 1 ∈ Set.Icc 0 L := (fourVarianceRange L) ▸
    (show b 0+b 1 ∈ (fun b : Fin 4 → ℝ => b 0 + b 1) '' fourFace L from ⟨b,hb,rfl⟩)
  refine ⟨mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx.2) hp.le,?_⟩
  constructor
  · intro h0
    have ht := congrArg (fun t : ℝ => t^2) (mul_left_cancel₀ hp.ne' h0)
    change (√(b 0+b 1))^2 = (√L)^2 at ht
    rw [sq_sqrt hx.1,sq_sqrt hL.le] at ht
    exact (hu hb).trans (congrArg (fourEndpoint L) ht)
  · rintro rfl
    rw [show fourEndpoint L L 0 + fourEndpoint L L 1 = L by norm_num [fourEndpoint] <;> ring]

end
open Lean in
run_cmd do
  for decl in [``fourEndpoint,
      ``fourDispersion,
      ``fourSwitch] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
