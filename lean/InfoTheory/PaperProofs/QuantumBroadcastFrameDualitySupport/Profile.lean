import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Face

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Measured
open Increment Real Set
open scoped Classical
variable {U D : Type} [Fintype U] [Fintype D]

/-- The measured energy of a diagonal is bounded above by the spectral
energy whenever the change of basis has doubly stochastic squared moduli. -/
lemma schur (P : D → D → ℝ) (hn : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) (hc : ∀ j, ∑ i, P i j = 1)
    (l : D → ℝ) (hl : ∀ i, 0 ≤ l i) :
    energy (fun i => ∑ j, P i j*l j) ≤ energy l := by
  calc
    _ ≤ ∑ i, ∑ j, P i j*phi (l j) := by
      apply Finset.sum_le_sum
      intro i _
      exact Real.convexOn_mul_log.map_sum_le (t:=Finset.univ) (w:=P i) (p:=l)
        (fun j _ => hn i j) (hr i) (fun j _ => hl j)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [energy,← Finset.sum_mul,hc,one_mul]

lemma scale_energy {V : Type} [Fintype V] (p : V → ℝ) (t : ℝ) :
    energy (t • p) = t * energy p + phi t * ∑ i, p i := by
  simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : t = 0
  · simp [e,phi]
  by_cases h : p i = 0
  · simp [h,phi]
  unfold phi
  rw [log_mul e h]
  ring

lemma scale_gain (M : U → D → ℝ) (h : ∀ u, ∑ i, M u i = 1) (p : U → ℝ) (t : ℝ) :
    gain M (t • p) = t * gain M p := by
  have hmix : mix M (t • p) = t • mix M p := by
    funext i
    simp [mix,Finset.mul_sum,mul_assoc]
  have hsum : ∑ i, mix M p i = ∑ u, p u := by
    unfold mix
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,h,mul_one]
  rw [gain,hmix,scale_energy,scale_energy,hsum,gain]
  ring

lemma cont_gain : Continuous (fun z : (U → ℝ) × (U → D → ℝ) => gain z.2 z.1) := by
  unfold gain energy mix
  apply Continuous.sub <;> apply continuous_finsetSum <;> intro i _
  · exact Real.continuous_mul_log.comp (by fun_prop)
  · exact Real.continuous_mul_log.comp (by fun_prop)

/-- The measurement basis can jump at multiple eigenvalues. Continuity of
the maximum only requires a compact set of measurement profiles. -/
lemma cont_envelope {K : Set (U → D → ℝ)} (hc : IsCompact K)
    (F : (U → ℝ) → ℝ) (h : ∀ p ∈ stdSimplex ℝ U,
      IsGreatest ((fun M => gain M p) '' K) (F p)) :
    ContinuousOn F (stdSimplex ℝ U) := by
  have hcont := hc.continuous_sSup (f:=fun p M => gain M p) cont_gain
  exact hcont.continuousOn.congr fun p hp => (h p hp).csSup_eq.symm

open Lean in
run_cmd do
  for n in #[``schur, ``scale_gain, ``cont_envelope] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Measured
end
