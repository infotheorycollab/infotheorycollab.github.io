import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.DisagreementPolytope
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.FiniteConverse
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ConverseLimit

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Filter Topology
noncomputable section

def agreeMin (p q γ : ℝ) := sInf (agreeObj p (1-2*q) '' agreeSet γ)

def disagreeMin (p q γ : ℝ) :=
  sInf (disagreeObj p (1-2*q) γ '' {t | |t| ≤ (1-γ^2)/2})

def couplingUpper (p q f : ℝ) := sInf ((fun γ =>
  (1-f) * agreeMin p q γ + f * disagreeMin p q γ) '' Set.Ico (0 : ℝ) 1)

/-- Simultaneous attainment in the scalar and unrestricted coupling
problems, with the cost order needed to drop the maximum in the converse. -/
theorem optimal_couplings {p q γ : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) :
    IsLeast (pairKL p q true '' {k | feasible γ true k}) (agreeMin p q γ) ∧
    IsLeast (pairKL p q false '' {k | feasible γ false k}) (disagreeMin p q γ) ∧
    agreeMin p q γ ≤ disagreeMin p q γ := by
  obtain ⟨x,hx,hm⟩ := agree_minimum hγ p (1-2*q)
  obtain ⟨t,ht,hn⟩ := disagree_minimum hγ p (1-2*q)
  have ha : agreeMin p q γ = agreeObj p (1-2*q) x := by
    refine IsLeast.csInf_eq ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hm z hz
  have hb : disagreeMin p q γ = disagreeObj p (1-2*q) γ t := by
    refine IsLeast.csInf_eq ⟨⟨t,ht,rfl⟩,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact hn s hs
  rw [ha,hb]
  exact ⟨agree_optimal hp hq hγ hx hm, disagree_optimal hp hq ht hn,
    agree_le_disagree hγ p (1-2*q) x hm t ht⟩

theorem optimized_converse {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (M : ℕ → ℕ) (hM : ∀ᶠ n in atTop, 2 ≤ M n) (f : ℝ)
    (hf : Tendsto (fun n => plotkinFraction (M n)) atTop (𝓝 f)) :
    upperExponent p q M ≤ couplingUpper p q f := by
  have hp' : 0 < p ∧ p < 1 := ⟨hp.1,by linarith [hp.2]⟩
  have hq' : 0 < q ∧ q < 1 := ⟨hq.1,by linarith [hq.2]⟩
  apply le_csInf ((Set.nonempty_Ico.mpr zero_lt_one).image _)
  rintro _ ⟨γ,hγ,rfl⟩
  have hg : 0 ≤ γ ∧ γ ≤ 1 := ⟨hγ.1,hγ.2.le⟩
  obtain ⟨ha,hb,hcd⟩ := optimal_couplings hp' hq' hg
  obtain ⟨a,ha,he⟩ := ha.1
  obtain ⟨b,hb,hd⟩ := hb.1
  let Q := fun y : Bool => if y then a else b
  have hQ (y : Bool) : feasible γ y (Q y) := by cases y; exact hb; exact ha
  obtain ⟨V,_,H⟩ := finite_coupling_converse hp hq hg Q (fun y => (hQ y).1)
    (fun y => feasible_mass (hQ y)) (fun y => (hQ y).2)
  have h₁ : stepBound Q p q 1 true = agreeMin p q γ := he
  have h₂ : stepBound Q p q 1 false = disagreeMin p q γ := hd
  let C := fun n => (1-plotkinFraction (M n))*agreeMin p q γ +
      plotkinFraction (M n)*disagreeMin p q γ
  refine converse_limit hp' hq' M hM C _ V ?_ ?_
  · exact ((tendsto_const_nhds.sub hf).mul tendsto_const_nhds).add
      (hf.mul tendsto_const_nhds)
  intro n hn enc dec
  have h := (H n (M n) hn enc dec).1
  have h₃ : agreeMin p q γ ≤ C n := by
    unfold C
    have hn' : 0 ≤ plotkinFraction (M n) := le_trans (by norm_num) (plotkin_bounds _ hn).1
    linarith only [mul_nonneg hn' (sub_nonneg.mpr hcd)]
  rw [h₁,h₂,max_eq_right h₃] at h
  exact h

theorem fixed_message_converse {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (m : ℕ) (hm : 2 ≤ m) :
    upperExponent p q (fun _ => m) ≤ couplingUpper p q (plotkinFraction m) :=
  optimized_converse hp hq _ (Eventually.of_forall fun _ => hm) _ tendsto_const_nhds

theorem growing_message_converse {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop) :
    upperExponent p q M ≤ couplingUpper p q (1/2) :=
  optimized_converse hp hq _ (hM.eventually (eventually_ge_atTop 2)) _ (plotkin_limit.comp hM)

def rateMessages (R : ℝ) (n : ℕ) := ⌈Real.exp (n*R)⌉₊

theorem rate_converse {p q R : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (hR : 0 < R) : upperExponent p q (rateMessages R) ≤ couplingUpper p q (1/2) := by
  apply growing_message_converse hp hq
  exact tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hR))

end
open Lean Elab Command in
run_cmd do
  for result in #[``optimal_couplings, ``fixed_message_converse, ``growing_message_converse,
      ``rate_converse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
