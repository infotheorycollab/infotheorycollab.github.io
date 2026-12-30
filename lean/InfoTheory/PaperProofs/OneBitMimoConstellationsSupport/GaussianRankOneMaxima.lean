import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianAnalytic
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCompactDual
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.DiscreteSubset

/-! Compact dual maximizer sets and the scalar reduction for proportional rows. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Real Set
open scoped Topology

variable {n : ℕ}

/-- The global maximizers of the two-row dual payoff form a compact set. -/
theorem isCompact_twoDualMaximizers (a₁ a₂ : Fin n → ℝ) {b price : ℝ}
    (hb : 0 ≤ b) (hp : 0 < price) :
    IsCompact {x | ∀ y, twoDualPayoff a₁ a₂ b price y ≤ twoDualPayoff a₁ a₂ b price x} := by
  let F := twoDualPayoff a₁ a₂ b price
  let S := {x | ∀ y, F y ≤ F x}
  have hc : IsClosed S := by
    have he : S = ⋂ y, {x | F y ≤ F x} := by ext x; simp [S]
    rw [he]
    exact isClosed_iInter fun y => isClosed_le continuous_const (continuous_twoDualPayoff a₁ a₂ b price)
  refine (isCompact_power_sublevel (n := n) ((2 * log 2 + b) / price)).of_isClosed_subset hc ?_
  intro x hx
  exact (twoDualPayoff_compact_max a₁ a₂ hb le_rfl hp le_rfl).2 x hx

private theorem finite_compact_analytic_level {f : ℝ → ℝ} {M : ℝ} {S : Set ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hneq : ∃ y, f y ≠ M)
    (hc : IsCompact S) (hS : ∀ x ∈ S, f x = M) : S.Finite := by
  apply hc.finite
  apply isDiscrete_iff_nhdsNE.mpr
  intro x _
  by_contra! hne
  have hmem : ∃ᶠ y in 𝓝[≠] x, y ∈ S := frequently_mem_iff_neBot.mpr hne
  have he : f = fun _ => M := hf.eq_of_frequently_eq analyticOnNhd_const (hmem.mono hS)
  obtain ⟨y, hy⟩ := hneq
  exact hy (congrFun he y)

theorem inputPower_pos_of_nonzero {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < inputPower x := by
  have hn : 0 ≤ inputPower x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  refine lt_of_le_of_ne hn ?_
  intro hz
  apply hx
  funext i
  exact (Finset.sum_sq_eq_zero_iff Finset.univ x).mp hz.symm i (Finset.mem_univ i)

theorem inputPower_smul (x : Fin n → ℝ) (t : ℝ) :
    inputPower (t • x) = t ^ 2 * inputPower x := by
  simp only [inputPower, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem rowReadout_smul (a x : Fin n → ℝ) (t : ℝ) :
    rowReadout a (t • x) = t * rowReadout a x := by
  simp only [rowReadout, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem scale_readout (a x : Fin n → ℝ) (t : ℝ) :
    rowReadout (t • a) x = t * rowReadout a x := by
  simp only [rowReadout, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem rowReadout_self (a : Fin n → ℝ) : rowReadout a a = inputPower a := by
  simp only [rowReadout, inputPower, pow_two]

private theorem projection_power_identity (a x : Fin n → ℝ) {t : ℝ}
    (ht : t * inputPower a = rowReadout a x) :
    inputPower (t • a) + inputPower (x - t • a) = inputPower x := by
  have hpoint (i : Fin n) : (x - t • a) i ^ 2 =
      x i ^ 2 - (2 * t) * (a i * x i) + t ^ 2 * a i ^ 2 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hnorm : inputPower (x - t • a) =
      inputPower x - (2 * t) * rowReadout a x + t ^ 2 * inputPower a := by
    simp only [inputPower, rowReadout, hpoint, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum]
  rw [inputPower_smul, hnorm, ← ht]
  ring

private theorem payoff_on_line_analytic (a₁ a₂ : Fin n → ℝ) (b price : ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => twoDualPayoff a₁ a₂ b price (t • a₁)) univ := by
  intro t _
  let u : ℝ → ℝ := fun s => s * rowReadout a₁ a₁
  let v : ℝ → ℝ := fun s => s * rowReadout a₂ a₁
  have hid : AnalyticAt ℝ (fun s : ℝ => s) t := analyticAt_id
  have h₁ : AnalyticAt ℝ u t := hid.fun_mul analyticAt_const
  have h₂ : AnalyticAt ℝ v t := hid.fun_mul analyticAt_const
  have hA₁ := (analyticAt_gaussianDivergence (u t)).comp (f := u) (x := t) h₁
  have hA₂ := (analyticAt_gaussianDivergence (v t)).comp (f := v) (x := t) h₂
  have hm₁ := (analyticAt_gaussianSignMean (u t)).comp (f := u) (x := t) h₁
  have hm₂ := (analyticAt_gaussianSignMean (v t)).comp (f := v) (x := t) h₂
  have hP : AnalyticAt ℝ (fun s : ℝ => price * (s ^ 2 * inputPower a₁)) t :=
    analyticAt_const.fun_mul ((hid.fun_pow 2).fun_mul analyticAt_const)
  simp_rw [twoDualPayoff, twoAmplitude, twoRowCorrelation_eq, rowReadout_smul, inputPower_smul]
  exact ((hA₁.fun_add hA₂).fun_sub (analyticAt_const.fun_mul (hm₁.fun_mul hm₂))).fun_sub hP

/-- A positive power price forces a maximizing input for proportional rows
to equal its orthogonal projection onto the common row line. -/
theorem twoDualMaximizer_proportional_projection {a : Fin n → ℝ} (ha : a ≠ 0)
    (c : ℝ) {b price : ℝ} (hp : 0 < price) {x : Fin n → ℝ}
    (hmax : ∀ y, twoDualPayoff a (c • a) b price y ≤ twoDualPayoff a (c • a) b price x) :
    (rowReadout a x / inputPower a) • a = x := by
  let t := rowReadout a x / inputPower a
  have haP := inputPower_pos_of_nonzero ha
  have ht : t * inputPower a = rowReadout a x := div_mul_cancel₀ _ haP.ne'
  by_contra hne
  have hres : 0 < inputPower (x - t • a) :=
    inputPower_pos_of_nonzero fun h => hne (sub_eq_zero.mp h).symm
  have hnorm := projection_power_identity a x ht
  have h₁ : rowReadout a (t • a) = rowReadout a x := by rw [rowReadout_smul, rowReadout_self, ht]
  have h₂ : rowReadout (c • a) (t • a) = rowReadout (c • a) x := by simp only [scale_readout, h₁]
  have h := hmax (t • a)
  simp only [twoDualPayoff, twoAmplitude, twoRowCorrelation_eq, h₁, h₂] at h
  have hlt : inputPower (t • a) < inputPower x := by linarith only [hnorm, hres]
  linarith only [h, mul_lt_mul_of_pos_left hlt hp]

/-- For proportional rows, every dual maximizer lies on the first row's line, and the
set of maximizers is finite. -/
theorem finite_twoDualMaximizers_proportional {a₁ : Fin n → ℝ} (ha : a₁ ≠ 0)
    (c : ℝ) {b price : ℝ} (hb : 0 ≤ b) (hp : 0 < price) :
    {x | ∀ y, twoDualPayoff a₁ (c • a₁) b price y ≤
      twoDualPayoff a₁ (c • a₁) b price x}.Finite := by
  let F := twoDualPayoff a₁ (c • a₁) b price
  let S := {x | ∀ y, F y ≤ F x}
  let projection := fun x : Fin n → ℝ => rowReadout a₁ x / inputPower a₁
  have haP := inputPower_pos_of_nonzero ha
  have hline (x : Fin n → ℝ) (hx : x ∈ S) : projection x • a₁ = x :=
    twoDualMaximizer_proportional_projection ha c hp hx
  obtain ⟨⟨x₀, _, hx₀⟩, hcut⟩ := twoDualPayoff_compact_max a₁ (c • a₁) hb le_rfl hp le_rfl
  let M := F x₀
  let G := fun t : ℝ => F (t • a₁)
  let cutoff := (2 * log 2 + b) / price
  let t := sqrt ((max cutoff 0 + 1) / inputPower a₁)
  have hout : cutoff < inputPower (t • a₁) := by
    rw [inputPower_smul, sq_sqrt (div_nonneg (by positivity) haP.le), div_mul_cancel₀ _ haP.ne']
    linarith only [le_max_left cutoff 0]
  have hneq : ∃ s, G s ≠ M := by
    refine ⟨t, fun h => hout.not_ge (hcut _ ?_)⟩
    intro y
    exact (hx₀ y).trans_eq h.symm
  have hc : IsCompact (projection '' S) := by
    refine (isCompact_twoDualMaximizers a₁ (c • a₁) hb hp).image ?_
    unfold projection rowReadout
    fun_prop
  have hlevel : ∀ s ∈ projection '' S, G s = M := by
    rintro _ ⟨x, hx, rfl⟩
    change F (projection x • a₁) = F x₀
    rw [hline x hx]
    exact le_antisymm (hx₀ x) (hx x₀)
  have hfin := finite_compact_analytic_level (payoff_on_line_analytic a₁ (c • a₁) b price)
    hneq hc hlevel
  apply (hfin.image (fun s : ℝ => s • a₁)).subset
  intro x hx
  exact ⟨projection x, ⟨x, hx, rfl⟩, hline x hx⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``isCompact_twoDualMaximizers, ``inputPower_pos_of_nonzero, ``inputPower_smul,
      ``rowReadout_smul, ``rowReadout_self, ``twoDualMaximizer_proportional_projection,
      ``finite_twoDualMaximizers_proportional] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
