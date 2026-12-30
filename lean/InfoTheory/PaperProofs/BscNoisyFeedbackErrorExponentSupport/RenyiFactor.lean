import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BinaryPair
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ReflectedPair
import Mathlib.Analysis.MeanInequalitiesPow

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
open Real
noncomputable section

def simulatedStep (p q : ℝ) (x : Bool) (b : Obs) :=
  (if b.1 = x then 1-p else p) * rad ((1-2*p)*(1-2*q)) x b.2

def ratioStep (p q : ℝ) (x : Bool) (b : Obs) :=
  rad ((1-2*p)*(1-2*q)) x b.2 / (if b.2 = b.1 then 1-q else q)

def renyiPhi (p q α : ℝ) :=
  let r := 1-2*q
  let a := 1-2*p
  (1-p)/2 * ((1+a*r)^α/(1+r)^(α-1) + (1-a*r)^α/(1-r)^(α-1)) +
    p/2 * ((1+a*r)^α/(1-r)^(α-1) + (1-a*r)^α/(1+r)^(α-1))

theorem renyi_atom (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b/2) * ((a/2)/(b/2))^α = (a^α/b^(α-1))/2 := by
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),Real.div_rpow ha.le hb.le,
    Real.rpow_sub_one hb.ne']
  field_simp

theorem simulated_bias {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2) :
    0 ≤ (1-2*p)*(1-2*q) ∧ (1-2*p)*(1-2*q) < 1 := by
  constructor
  · exact mul_nonneg (by linarith [hp.2]) (by linarith [hq.2])
  · nlinarith [hp.1,hp.2,hq.1,hq.2]

theorem renyi_one_step {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (α : ℝ) (x : Bool) :
    (∑ b, trueStep p q x b * (ratioStep p q x b)^α) = renyiPhi p q α := by
  let a := (1-2*p)*(1-2*q)
  let r := 1-2*q
  have ha : 0 < 1+a := by unfold a; linarith [(simulated_bias hp hq).1]
  have hb : 0 < 1-a := sub_pos.mpr (simulated_bias hp hq).2
  have hc : 0 < 1+r := by unfold r; linarith [hq.2]
  have hd : 0 < 1-r := by unfold r; linarith [hq.1]
  have h₁ := renyi_atom α ha hc
  have h₂ := renyi_atom α hb hd
  have h₃ := renyi_atom α ha hd
  have h₄ := renyi_atom α hb hc
  have he : (1+r)/2 = 1-q := by unfold r; ring
  have hf : (1-r)/2 = q := by unfold r; ring
  rw [he] at h₁ h₄
  rw [hf] at h₂ h₃
  unfold a r at h₁ h₂ h₃ h₄
  cases x <;> simp [Fintype.sum_prod_type,trueStep,ratioStep,rad,renyiPhi,mul_assoc,
    h₁,h₂,h₃,h₄] <;> ring

variable {m n : ℕ}

def simLaw (p q : ℝ) (enc : FeedbackEncoder m n) (i : Fin m) : Step Obs n :=
  fun t x => simulatedStep p q (enc t i (Prod.snd ∘ x))

def pathRatio (p q : ℝ) (enc : FeedbackEncoder m n) (i : Fin m) : Step Obs n :=
  fun t x => ratioStep p q (enc t i (Prod.snd ∘ x))

theorem ratio_identity (p : ℝ) {q : ℝ} (hq : 0 < q ∧ q < 1/2)
    (enc : FeedbackEncoder m n) (i : Fin m) (y : Fin n → Obs) :
    path (observed p q enc i) y * path (pathRatio p q enc i) y = path (simLaw p q enc i) y := by
  unfold path
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold observed pathRatio simLaw trueStep ratioStep simulatedStep
  rw [mul_assoc]
  congr 1
  apply mul_div_cancel₀
  split <;> linarith [hq.1,hq.2]

theorem renyi_factor {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (α : ℝ) (enc : FeedbackEncoder m n) (i : Fin m) :
    (∑ y, path (observed p q enc i) y * (path (pathRatio p q enc i) y)^α) =
      (renyiPhi p q α)^n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [causal_sum]
    have hh (x : Fin n → Obs) (a : Obs) :
        path (observed p q enc i) (Fin.snoc x a) * (path (pathRatio p q enc i) (Fin.snoc x a))^α =
        (path (observed p q (initEncoder enc) i) x * (path (pathRatio p q (initEncoder enc) i) x)^α) *
        (trueStep p q (enc (Fin.last n) i (Prod.snd ∘ x)) a *
         (ratioStep p q (enc (Fin.last n) i (Prod.snd ∘ x)) a)^α) := by
      have hr (u : Bool) (b : Obs) : 0 ≤ ratioStep p q u b :=
        div_nonneg (rad_nonneg ⟨(simulated_bias hp hq).1,(simulated_bias hp hq).2.le⟩ _ _)
          (by split <;> linarith [hq.1,hq.2])
      rw [path_snoc,path_snoc,Real.mul_rpow]
      · exact mul_mul_mul_comm _ _ _ _
      · exact Finset.prod_nonneg fun t _ => hr _ _
      · exact hr _ _
    simp_rw [hh,← Finset.mul_sum,renyi_one_step hp hq]
    rw [← Finset.sum_mul, ih,pow_succ]
end

open Lean Elab Command in
run_cmd do
  for result in #[``ratio_identity,``renyi_factor] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
