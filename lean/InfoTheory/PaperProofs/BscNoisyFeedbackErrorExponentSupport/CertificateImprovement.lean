import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateSignal
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificatePrior
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonEndpoint

/-! Table IV compares every prior root on the stated branch with the unique identification root and then applies the operational theorem. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real Set
noncomputable section

def Comparison (p r u q k : ℝ) : Prop :=
  (r-1/2000000 < lpOne p ∧ lpOne p < r+1/2000000) ∧
  lpOne p ∈ Ico (burnashevRate p) (criticalRate p) ∧
  expurgatedRate p < lpOne p ∧ 0 < q ∧ k*u < q ∧
  (∀ y, priorRoot p (lpOne p) y → y < u ∧ k*y < q) ∧
  ∃ z ∈ Ioo q (1/2),
    (∀ t ∈ Icc (0:ℝ) (1/2),
      identificationInfo p t (shellDistance p) = lpOne p - expurgatedRate p ↔ t = z) ∧
    Ico (0:ℝ) z ⊆ strictGainSet p (lpOne p) ∧ z ≤ strictThreshold p (lpOne p)

theorem improvement {p r u q k : ℚ} {w : Window} {v : Prior} {a : Signal}
    (hw : w.check p r = true) (hv : v.check w p u = true)
    (ha : a.check w p q = true) (hk : 0 < k ∧ k*u < q) :
    Comparison p r u q k := by
  have h := Window.valid hw
  have hi : lpOne p ∈ Ico (burnashevRate p) (criticalRate p) :=
    ⟨lp_endpoint h.hp,h.interval.2⟩
  obtain ⟨hq,hq'⟩ := Signal.bound h ha
  have hk' : (k:ℝ)*u < (q:ℝ) := by exact_mod_cast hk.2
  refine ⟨h.rounded,hi,h.interval.1,hq.1,hk',?_,?_⟩
  · intro y hy
    have hu := Prior.bound h hv y hy
    exact ⟨hu,(mul_lt_mul_of_pos_left hu (by exact_mod_cast hk.1 : 0 < (k:ℝ))).trans hk'⟩
  obtain ⟨_,_,z,hz,he,hz',hu,hg,ht,_⟩ := Johnson.positive_threshold h.hp hi
  obtain ⟨b,_,_,_,hb⟩ := identification_threshold h.hp ⟨h.interval.1.le,h.interval.2⟩
  have hx := (hb z ⟨hz.1.le,hz.2⟩).1.mp he
  have hqz := (hb q ⟨hq.1.le,hq.2.le⟩).2.mp hq'
  exact ⟨z,⟨hqz.trans_eq hx.symm,lt_of_le_of_ne hz.2
    (fun e => h.interval.1.ne ((hz'.mp e).symm))⟩,hu,hg,ht⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``improvement] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
