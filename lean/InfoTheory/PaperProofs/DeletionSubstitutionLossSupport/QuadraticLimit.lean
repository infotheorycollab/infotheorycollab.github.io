import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.QuadraticPhase

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (A : Form ι) (p : Bias ι)

theorem scalar_error {R ρ : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, ∑ j, |A.c i j| ≤ R)
    (hr0 : 0 ≤ ρ) (hr : ∀ i, |p.r i| ≤ ρ)
    {C D : ℝ → ℝ} (hC : ∀ z, HasDerivAt C (D z) z) (hD : ∀ z, HasDerivAt D (-C z) z)
    (hL : ∀ x y, |C x-C y| ≤ |x-y|) (hB : ∀ x, |C x| ≤ 1) :
    |avg p (fun y => C (statistic A p y)) - exp (-(energy A/2)/2)*C 0| ≤
      √(2 * Fintype.card ι * (R*ρ)^2) + 3/2*(ρ+8*R)*energy A := by
  apply (abs_sub_le _ (avg p (fun y => C (Z A p y))) _).trans
  apply add_le_add _ (phase_limit_error A p hR0 hR hr0 hr hC hD hL hB)
  rw [← avg_sub]
  apply (avg_abs p _).trans
  apply (avg_mono p (fun y => hL (statistic A p y) (Z A p y))).trans
  simp_rw [expansion]
  apply le_sqrt_of_sq_le
  apply (avg_second p _).trans
  apply (dot_second p _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ _ : ι, (R*ρ)^2 :=
      Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (field A p.r i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (field_bound A hR hr0 p.r hr i) 2
    _ = _ := by simp

open Filter Topology

theorem scalar_limit {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    (A : ∀ n, Form (I n)) (p : ∀ n, Bias (I n)) {R ρ : ℕ → ℝ} {v : ℝ}
    (hR : Tendsto R atTop (𝓝 0)) (hr : Tendsto ρ atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 ≤ R n ∧ (∀ i, ∑ j, |(A n).c i j| ≤ R n) ∧
      0 ≤ ρ n ∧ (∀ i, |(p n).r i| ≤ ρ n))
    (h1 : Tendsto (fun n => (Fintype.card (I n):ℝ) * (R n*ρ n)^2) atTop (𝓝 0))
    (h2 : Tendsto (fun n => energy (A n)/2) atTop (𝓝 v))
    {C D : ℝ → ℝ} (hC : ∀ z, HasDerivAt C (D z) z) (hD : ∀ z, HasDerivAt D (-C z) z)
    (hL : ∀ x y, |C x-C y| ≤ |x-y|) (hB : ∀ x, |C x| ≤ 1) :
    Tendsto (fun n => avg (p n) (fun y => C (statistic (A n) (p n) y))) atTop
      (𝓝 (exp (-v/2)*C 0)) := by
  have hl := (Real.continuous_exp.continuousAt.tendsto.comp (h2.neg.div_const 2)).mul_const (C 0)
  have he : Tendsto (fun n => √(2 * Fintype.card (I n) * (R n*ρ n)^2) +
      3/2*(ρ n+8*R n)*energy (A n)) atTop (𝓝 0) := by
    have ha : Tendsto (fun n => energy (A n)) atTop (𝓝 (v*2)) := by
      simpa using h2.mul_const 2
    simpa [mul_assoc] using ((h1.const_mul 2).sqrt).add
      (((hr.add (hR.const_mul 8)).const_mul (3/2)).mul ha)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hb, he.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp hl (ε/2) (half_pos hε)] with n hn he' ht
  have hh := scalar_error (A n) (p n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 hC hD hL hB
  rw [Real.dist_eq] at ht ⊢
  apply (abs_sub_le _ (exp (-(energy (A n)/2)/2)*C 0) _).trans_lt
  exact (add_lt_add (hh.trans_lt he') ht).trans_eq (add_halves ε)

run_cmd do
  for result in #[``scalar_error, ``scalar_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
