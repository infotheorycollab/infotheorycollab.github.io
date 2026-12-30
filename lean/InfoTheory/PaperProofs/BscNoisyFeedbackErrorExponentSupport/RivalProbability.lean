import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PrefixScore

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {m : ℕ} {S : Type} [Fintype S] [DecidableEq S]

theorem signMoment_nonneg {u : ℝ} (hu : |u| < 1) (s : ℝ) : 0 ≤ signMoment u s := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hu
  have h₃ : 0 < 1+u := by linarith
  have h₄ : 0 < 1-u := by linarith
  unfold signMoment
  positivity

theorem sign_product_bound (μ h : Fin m → ℝ) (hμ : ∀ t, |μ t| < 1) (a : ℝ) :
    (∏ t, signMoment (μ t) (a*h t)) ≤
      exp (a*(∑ t, h t*μ t)+a^2/2*(∑ t, (h t)^2*ksProxy |μ t|)) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,exp_sum]
  refine Finset.prod_le_prod₀ (fun t _ => signMoment_nonneg (hμ t) _) (fun t _ => ?_)
  refine (ks_moment_signed (hμ t) (a*h t)).trans_eq ?_
  congr 1
  ring

theorem state_tail {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hu : |(1-2*p)*(1-2*q)| < 1) (x y : Word m) (g : Word m → S) (s : S)
    (h : Fin m → ℝ) (a V D : ℝ) (ha : 0 ≤ a)
    (hV : ∑ t, (h t)^2 * ksProxy |reflectedMean p q (x t) (y t)| ≤ V)
    (hD : ∀ z, g z = s →
      D ≤ ∑ t, h t*(bitSign (z t)-reflectedMean p q (x t) (y t))) :
    stateProbability p q x y g s ≤ exp (a^2/2*V-a*D) := by
  let μ := fun t => reflectedMean p q (x t) (y t)
  have hm (t) : |μ t| < 1 := by
    rw [abs_mul] at hu
    cases hx : x t <;> cases hy : y t <;>
      simp [μ,hx,hy,reflectedMean,bitSign,hu]
  let v := a*(D+∑ t, h t*μ t)
  have hscore (z) (hz : g z = s) : v ≤ ∑ t, a*h t*bitSign (z t) := by
    have h₀ : D ≤ ∑ t, h t*(bitSign (z t)-μ t) := hD z hz
    simp only [mul_sub,Finset.sum_sub_distrib] at h₀
    unfold v
    simp only [mul_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp h₀) ha
  have he := (state_chernoff hp hq x y g s (fun t => a*h t) v hscore).trans
    (sign_product_bound μ h hm a)
  apply (mul_le_mul_iff_left₀ (exp_pos v)).mp
  refine he.trans ?_
  rw [← exp_add,exp_le_exp]
  unfold v μ
  linarith only [mul_le_mul_of_nonneg_left hV (show 0 ≤ a^2/2 by positivity)]

end
open Lean Elab Command in
run_cmd do
  for result in #[``sign_product_bound,``state_tail,``signMoment_nonneg] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

def rivalSlack (L : ℝ) := L^2 + L

theorem tilt_parameters {u : ℝ} (hu : 0 < u ∧ u < 1) :
    0 < cycleTilt u ∧ cycleTilt u ≤ 1 ∧
    (cycleTilt u)^2/2*echoVariance u = ksGain u ∧ cycleTilt u*u/2 = 2*ksGain u := by
  have hv := (proxy_bounds hu).1
  have hd : 0 < 1+ksProxy u := by positivity
  unfold cycleTilt echoVariance ksGain
  refine ⟨div_pos hu.1 hd,(div_le_iff₀ hd).mpr (by linarith [hu.2]),?_,?_⟩ <;>
    field_simp <;> ring

theorem rival_tilt_exponent {u ε m N L D A : ℝ}
    (hu : 0 < u ∧ u < 1) (he : 0 ≤ ε) (hm : 0 ≤ m) (hn : 0 ≤ N) (hL : N ≤ L) (hd : D ≤ A) :
    (cycleTilt u)^2/2*(echoVariance u*m*A + ε*N^2) -
      cycleTilt u*(m*(u/2)*A-2*(u/2)*ε*N) ≤ -m*ksGain u*D + ε*rivalSlack L := by
  obtain ⟨ha,hb,hc,hf⟩ := tilt_parameters hu
  have h₀ : 0 ≤ ksGain u := le_trans (by positivity) (ks_gain_bounds hu).1
  have h₁ : cycleTilt u*u*N ≤ L :=
    (mul_le_of_le_one_left hn ((mul_le_of_le_one_left hu.1.le hb).trans hu.2.le)).trans hL
  have h₂ : (cycleTilt u)^2/2*N^2 ≤ L^2 := by
    refine le_trans (mul_le_of_le_one_left (sq_nonneg _) ?_) (pow_le_pow_left₀ hn hL 2)
    nlinarith [ha,hb]
  have h₃ : (cycleTilt u)^2/2*(echoVariance u*m*A + ε*N^2) -
      cycleTilt u*(m*(u/2)*A-2*(u/2)*ε*N) =
        -m*ksGain u*A+ε*((cycleTilt u)^2/2*N^2+cycleTilt u*u*N) := by
    linear_combination m*A*hc - m*A*hf
  rw [h₃,rivalSlack]
  have hneg := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) h₀
  exact add_le_add (mul_le_mul_of_nonpos_left hd hneg)
    (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) he)

theorem rival_signal {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2) :
    0 < (1-2*p)*(1-2*q) ∧ (1-2*p)*(1-2*q) < 1 := by
  have ha : 0 < 1-2*p := by linarith [hp.2]
  exact ⟨mul_pos ha (by linarith [hq.2]),lt_of_le_of_lt
    (mul_le_of_le_one_right ha.le (show 1-2*q ≤ 1 by linarith [hq.1])) (by linarith [hp.1])⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``tilt_parameters,``rival_tilt_exponent,``rival_signal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {m M K : ℕ} {τ : ℝ}
abbrev RivalState (M K : ℕ) (τ : ℝ) := SparseDigits M K (rivalBudget τ)

def rivalRule (ht : RivalGrid K τ) (x : Fin M → Word m) (u : ℝ)
    (i : Fin M) (z : Word m) : RivalState M K τ :=
  (exists_score_witness ht i (scoreVector x (u/2) z)).choose

def rivalOutput (i : Fin M) (v : RivalState M K τ) : RivalVector M :=
  if v.val i = 0 then resetWeights (rivalScale τ v.val) else 0

theorem rivalOutput_valid (ht : RivalGrid K τ) (i : Fin M) (v : RivalState M K τ) :
    ValidRival i (rivalOutput i v) := by
  unfold rivalOutput resetWeights
  split_ifs with h he
  · exact ⟨by simp [rivalScale,h],digit_range ht _,he⟩
  all_goals exact ⟨rfl,by intro k; norm_num,by norm_num [rivalEnergy]⟩

theorem rival_rule_spec (ht : RivalGrid K τ) (x : Fin M → Word m) (u : ℝ)
    (i : Fin M) (z : Word m) {v : RivalState M K τ} (hv : rivalRule ht x u i z = v) :
    ScoreWitness K τ i (scoreVector x (u/2) z) v ∧
    rivalOutput i v = resetWeights (rivalScale τ v.val) := by
  have hh : ScoreWitness K τ i (scoreVector x (u/2) z) v := by
    rw [← hv]
    exact (exists_score_witness ht i _).choose_spec
  have he : v.val i = 0 := by
    rcases hh.kept i with h|h <;> simp [h,scoreDigits]
  exact ⟨hh,by rw [rivalOutput,ite_eq_left he]⟩

theorem rival_probability {p q ε : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2)
    (ht : RivalGrid K τ) {x : Fin M → Word m} (hx : FlatPrefix x ε) (hm : 0 < m)
    {i j : Fin M} (hij : i ≠ j) (v : RivalState M K τ) :
    let u := (1-2*p)*(1-2*q)
    stateProbability p q (x i) (x j) (rivalRule ht x u i) v ≤
      exp (-(m:ℝ)*ksGain u*rivalCost τ j (rivalOutput i v) +
        ε*rivalSlack (normBudget τ)) := by
  intro u
  have hu : 0 < u ∧ u < 1 := rival_signal hp hq
  by_cases hv : ∃ z, rivalRule ht x u i z = v
  · obtain ⟨z₀,hz₀⟩ := hv
    obtain ⟨hw,ho⟩ := rival_rule_spec ht x u i z₀ hz₀
    let b := rivalDirection τ j (rivalScale τ v.val)
    obtain ⟨_,hi,hL,hd,_⟩ := direction_package ht hij hw
    rw [ho]
    have hn : 0 ≤ rivalNorm b := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine le_trans ?_ (exp_le_exp.mpr (rival_tilt_exponent hu hx.nonneg
      (Nat.cast_nonneg (α:=ℝ) m) hn hL hd))
    apply state_tail ⟨hp.1.le,by linarith [hp.2]⟩ ⟨hq.1,by linarith [hq.2]⟩
      (by rw [abs_of_pos hu.1]; exact hu.2) _ _ _ _ (combinedRow x b) _ _ _
      (tilt_parameters hu).1.le (prefix_variance hx hij b hi hu)
    intro z hz
    exact centered_score hx hm j b hi hu.1 z
      (direction_score ht hij (rival_rule_spec ht x u i z hz).1).2
  · push Not at hv
    rw [stateProbability_echo]
    simp only [ite_eq_right (hv _),Finset.sum_const_zero]
    exact (exp_pos _).le

end
open Lean Elab Command in
run_cmd do
  for result in #[``rivalOutput_valid,``rival_rule_spec,``rival_probability] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
