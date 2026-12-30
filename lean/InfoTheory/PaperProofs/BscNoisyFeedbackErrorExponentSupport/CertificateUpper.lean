import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateWitness

/-! A verified rational row bounds the optimized coupling converse, including
all noisier feedback channels in the open crossover interval. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real

theorem scalar_upper {p q f g t : ℝ} {x : Params}
    (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2) (hf : 0 ≤ f ∧ f ≤ 1)
    (hg : g ∈ Set.Ico (0:ℝ) 1) (hx : x ∈ agreeSet g) (ht : |t| ≤ (1-g^2)/2) :
    couplingUpper p q f ≤
      (1-f)*agreeObj p (1-2*q) x + f*disagreeObj p (1-2*q) g t := by
  have hb : BddBelow ((fun γ => (1-f)*agreeMin p q γ + f*disagreeMin p q γ) ''
      Set.Ico (0:ℝ) 1) := by
    refine ⟨-(∑ b, trueStep p q true b),?_⟩
    rintro _ ⟨γ,hγ,rfl⟩
    have hp₁ : 0 < p ∧ p < 1 := ⟨hp.1,by linarith [hp.2]⟩
    have hq₁ : 0 < q ∧ q < 1 := ⟨hq.1,by linarith [hq.2]⟩
    obtain ⟨ha,_,ho⟩ := optimal_couplings hp₁ hq₁ (γ:=γ) ⟨hγ.1,hγ.2.le⟩
    obtain ⟨k,hk,hk'⟩ := ha.1
    have hl := local_lower hp₁ hq₁ k (show feasible γ true k from hk).1 true
    dsimp only
    linarith only [hl,hk',mul_le_mul_of_nonneg_left ho hf.1]
  refine (csInf_le hb ⟨g,hg,rfl⟩).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hf.2)) (mul_le_mul_of_nonneg_left ?_ hf.1))
  · obtain ⟨a,_,ha⟩ := agree_minimum (γ:=g) ⟨hg.1,hg.2.le⟩ p (1-2*q)
    unfold agreeMin
    refine csInf_le ?_ ⟨x,hx,rfl⟩
    exact ⟨agreeObj p (1-2*q) a,by rintro _ ⟨y,hy,rfl⟩; exact ha y hy⟩
  · obtain ⟨b,_,hb⟩ := disagree_minimum (γ:=g) ⟨hg.1,hg.2.le⟩ p (1-2*q)
    unfold disagreeMin
    refine csInf_le ?_ ⟨t,ht,rfl⟩
    exact ⟨disagreeObj p (1-2*q) g b,by rintro _ ⟨y,hy,rfl⟩; exact hb y hy⟩

def Witness.valid (w : Witness) (p q f U : ℚ) : Bool :=
  w.check p q && decide (0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ 0 ≤ f ∧ f ≤ 1 ∧ w.cost f ≤ U)

theorem Witness.upper {w : Witness} {p q f U : ℚ} (h : w.valid p q f U = true) :
    couplingUpper p q f ≤ (U:ℝ) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h,hp,hp',hq,hq',hf,hf',hU⟩ := h
  obtain ⟨hw,h₁,h₂⟩ := w.objectives h
  obtain ⟨hg,hx,ht⟩ := w.admissible hw
  have hf₀ : 0 ≤ (f:ℝ) ∧ (f:ℝ) ≤ 1 := by exact_mod_cast And.intro hf hf'
  have hu : (w.cost f:ℝ) ≤ (U:ℝ) := Rat.cast_le.mpr hU
  unfold cost at hu
  push_cast at hu
  exact (scalar_upper (p:=(p:ℝ)) (q:=(q:ℝ)) ⟨by exact_mod_cast hp,by simpa using (Rat.cast_lt (K:=ℝ)).mpr hp'⟩
    ⟨by exact_mod_cast hq,by simpa using (Rat.cast_lt (K:=ℝ)).mpr hq'⟩ hf₀ hg hx ht).trans
    ((add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hf₀.2))
      (mul_le_mul_of_nonneg_left h₂ hf₀.1)).trans hu)

open Lean Elab Command in
run_cmd do
  for result in #[``scalar_upper,``Witness.upper] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
