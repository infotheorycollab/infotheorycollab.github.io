import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.FairComparison
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RenyiFinite

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Filter Real
noncomputable section

def asymptoticExponent (upper : Bool) (p q : ℝ) (M : ℕ → ℕ) :=
  if upper then limsup (fun n => blockExponent p q n (M n)) atTop
  else liminf (fun n => blockExponent p q n (M n)) atTop

theorem transfer_comparison (upper : Bool) {p q : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 < q ∧ q < 1/2) (M : ℕ → ℕ) (hM : ∀ᶠ n in atTop, 2 ≤ M n)
    (g : ℝ → ℝ) (hg : Monotone g) (hc : Continuous g)
    (h : ∀ n m, 0 < n → 2 ≤ m → blockExponent p q n m ≤ g (blockExponent p (1/2) n m)) :
    asymptoticExponent upper p (1/2) M ≤ asymptoticExponent upper p q M ∧
    asymptoticExponent upper p q M ≤ g (asymptoticExponent upper p (1/2) M) := by
  let X := fun n => blockExponent p (1/2) n (M n)
  let Y := fun n => blockExponent p q n (M n)
  let B := log 2 - log (p*q)
  have H : ∀ᶠ n in atTop, 0 ≤ X n ∧ X n ≤ Y n ∧ Y n ≤ B ∧ Y n ≤ g (X n) := by
    filter_upwards [hM,eventually_gt_atTop 0] with n hm hn
    obtain ⟨h₁,h₂,h₃,_⟩ := block_bounds hp hq hn hm
    exact ⟨h₁,h₂,h₃,h _ _ hn hm⟩
  have hX₀ : IsBoundedUnder (· ≥ ·) atTop X :=
    isBoundedUnder_of_eventually_ge (a := 0) (H.mono fun _ h => h.1)
  have hX : IsBoundedUnder (· ≤ ·) atTop X :=
    isBoundedUnder_of_eventually_le (a := B) (H.mono fun _ h => h.2.1.trans h.2.2.1)
  have hY₀ : IsBoundedUnder (· ≥ ·) atTop Y :=
    isBoundedUnder_of_eventually_ge (a := 0) (H.mono fun _ h => h.1.trans h.2.1)
  have hY : IsBoundedUnder (· ≤ ·) atTop Y :=
    isBoundedUnder_of_eventually_le (a := B) (H.mono fun _ h => h.2.2.1)
  have hG₀ : IsBoundedUnder (· ≥ ·) atTop (g ∘ X) :=
    isBoundedUnder_of_eventually_ge (a := g 0) (H.mono fun _ h => hg h.1)
  have hG : IsBoundedUnder (· ≤ ·) atTop (g ∘ X) :=
    isBoundedUnder_of_eventually_le (a := g B) (H.mono fun _ h => hg (h.2.1.trans h.2.2.1))
  have hxy : X ≤ᶠ[atTop] Y := H.mono fun _ h => h.2.1
  have hyg : Y ≤ᶠ[atTop] g ∘ X := H.mono fun _ h => h.2.2.2
  cases upper
  · refine ⟨liminf_le_liminf hxy hX₀ hY.isCoboundedUnder_ge,
      (liminf_le_liminf hyg hY₀ hG.isCoboundedUnder_ge).trans_eq ?_⟩
    exact (hg.map_limsInf_of_continuousAt (F := atTop.map X)
      hc.continuousAt hX.isCoboundedUnder_ge hX₀).symm
  · refine ⟨limsup_le_limsup hxy hX₀.isCoboundedUnder_le hY,
      (limsup_le_limsup hyg hY₀.isCoboundedUnder_le hG).trans_eq ?_⟩
    exact (hg.map_limsSup_of_continuousAt (F := atTop.map X)
      hc.continuousAt hX hX₀.isCoboundedUnder_le).symm

theorem renyi_asymptotic (upper : Bool) {p q α : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 < q ∧ q < 1/2) (hα : 1 < α) (M : ℕ → ℕ) (hM : ∀ᶠ n in atTop, 2 ≤ M n) :
    asymptoticExponent upper p q M ≤
      α/(α-1)*asymptoticExponent upper p (1/2) M + log (renyiPhi p q α)/(α-1) := by
  have hm : 0 ≤ α/(α-1) := div_nonneg (by linarith) (by linarith)
  exact (transfer_comparison upper hp hq M hM (fun x => α/(α-1)*x + log (renyiPhi p q α)/(α-1))
    (fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left h hm) le_rfl) (by fun_prop)
    (fun _ _ hn h => renyi_finite hn h hp hq hα)).2

theorem uniform_exponent_bound (upper : Bool) {p q : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 1/4 ≤ q ∧ q < 1/2) (M : ℕ → ℕ) (hM : ∀ᶠ n in atTop, 2 ≤ M n) :
    |asymptoticExponent upper p q M - asymptoticExponent upper p (1/2) M| ≤ 2*(1-2*q) := by
  have hq' : 0 < q ∧ q < 1/2 := ⟨by linarith [hq.1],hq.2⟩
  obtain ⟨h₁,h₂⟩ := transfer_comparison upper hp hq' M hM (fun x => x + -log (2*q))
    (fun _ _ h => by linarith) (by fun_prop) (fun _ _ hn h => (block_bounds hp hq' hn h).2.2.2)
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  have h₃ : 0 < 2*q := by linarith [hq.1]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h₃)
  rw [Real.log_inv] at hl
  have hh : (2*q)⁻¹ ≤ 1+2*(1-2*q) := by
    rw [inv_le_iff_one_le_mul₀ h₃]
    nlinarith [hq.1,hq.2]
  linarith only [h₂,hl,hh]

end
open Lean Elab Command in
run_cmd do
  for result in #[``renyi_asymptotic,``uniform_exponent_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
