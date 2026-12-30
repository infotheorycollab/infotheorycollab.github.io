import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateSingle

/-! Four blocks suffice up to exponent one, covering the entire KL and testing range. The split has no cost in the limiting coefficient. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

private theorem moderateInduction (P : ProbDist Z) (f : Z → ℝ) {μ V B : ℝ}
    (hm : ∑ z, P.pmf z * f z = μ)
    (hv : ∑ z, P.pmf z * (f z-μ)^2 = V) (hV : 0 < V)
    (hb : ∀ z, |f z-μ| ≤ B) (hB : 0 < B)
    (k : ℕ) {c r A : ℝ} (hc : 0 < c) (hcr : c^2 < 2*r) (hr : r ≤ 2^k/4) (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : Fin n → ProbDist Z) (s : Finset (Fin n)),
      A*√n ≤ (s.card:ℝ) → (∀ i ∈ s, R i = P) →
      1/(n:ℝ)^r ≤ eventMass (trueWordLaw R) (moderateTail s f μ V (c*√(log n))) := by
  induction k generalizing r c A with
  | zero =>
    rw [pow_zero] at hr
    exact moderate_single P f hm hv hV hb hB hc hcr hr ha
  | succ k ih =>
    obtain ⟨u,hu,hu'⟩ := exists_between (show c^2/2 < r by linarith)
    have hp : 0 < u := lt_trans (by positivity) hu
    let d := √u
    have hd : 0 < d := sqrt_pos.mpr hp
    have he : d^2 = u := sq_sqrt hp.le
    have hgap : 0 < 2*d^2-c^2 := by linarith only [hu,he]
    rw [pow_succ] at hr
    have ht : Tendsto (fun n : ℕ => A*√n) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
    have hh := ih (r := r/2) hd (by linarith only [he,hu']) (by linarith only [hr])
      (show 0 < A/4 by positivity)
    filter_upwards [hh,ht.eventually (eventually_ge_atTop (2*d^2/(2*d^2-c^2))),
      ht.eventually (eventually_ge_atTop 2),eventually_gt_atTop 1] with n hh' hx h2 hn R s hs hR
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hlog := log_pos hn'
    have hsq : (1/(n:ℝ)^(r/2))^2 = 1/(n:ℝ)^r := by
      rw [div_pow,one_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),show r/2*(↑(2:ℕ):ℝ) = r by push_cast; ring]
    rw [← hsq]
    apply moderate_double R f μ hc hd hV (show 0 ≤ 1/(n:ℝ)^(r/2) by positivity) (sqrt_nonneg (log n)) s
    · linarith only [(div_le_iff₀ hgap).mp (hx.trans hs)]
    intro a hat hcount
    have hc' : (s.card:ℝ) ≤ 2*a.card+1 := by exact_mod_cast hcount
    exact hh' R a (by linarith only [hc',hs,h2]) (fun i hi => hR i (hat hi))

theorem moderate_uniform (P : ProbDist Z) (f : Z → ℝ) {μ V B : ℝ}
    (hm : ∑ z, P.pmf z * f z = μ)
    (hv : ∑ z, P.pmf z * (f z-μ)^2 = V) (hV : 0 < V)
    (hb : ∀ z, |f z-μ| ≤ B) (hB : 0 < B)
    {c r A : ℝ} (hc : 0 < c) (hcr : c^2 < 2*r) (hr : r ≤ 1) (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : Fin n → ProbDist Z) (s : Finset (Fin n)),
      A*√n ≤ (s.card:ℝ) → (∀ i ∈ s, R i = P) →
      1/(n:ℝ)^r ≤ eventMass (trueWordLaw R) (moderateTail s f μ V (c*√(log n))) :=
  moderateInduction P f hm hv hV hb hB 2 hc hcr (by norm_num; exact hr) ha

end
open Lean in
run_cmd do
  for decl in [``moderate_uniform] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
