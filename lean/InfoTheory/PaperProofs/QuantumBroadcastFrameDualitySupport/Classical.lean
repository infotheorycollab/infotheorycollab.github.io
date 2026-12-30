import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BinaryWitness
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Strong

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
open Set Matrix Spectral Measured TwoBasis
open scoped Classical Matrix
variable {L : Type} {d : ℕ} [Fintype L] [NeZero d] (a : Bases (Fin 2) d)

lemma ordinary {μ : ℝ} (hm : μ ∈ Icc (0:ℝ) 1) (ha : a.Peak μ)
    (p : ProbDist (Fin 2 × Fin d)) :
    (1-μ)*S p (first a.channel id) ≤ S p (second a.channel id) := by
  let A := family a.channel
  let q := ProbDist.fst p
  have hq : q.pmf ∈ stdSimplex ℝ (Fin 2) := ⟨q.nonneg,q.sum_one⟩
  have hv : A.Pure a.vec := fun _ _ _ _ => rfl
  obtain ⟨f,hf⟩ := A.reduction hq (posterior_law p).1
  rw [(posterior_law p).2,Ensemble.objective,A.state_columns hv] at hf
  obtain ⟨c,hc,he⟩ := ha.1 (f 0) (f 1)
  have hcross : Family.cross a.vec f = (c:ℂ) := (a.cross_eq f).trans he
  obtain ⟨hp,heq⟩ := Family.coin_form hq
  have hc' : c ∈ Icc (0:ℝ) 1 := ⟨hc.1,hc.2.trans hm.2⟩
  rw [sub_le_sub_iff_right,heq,binary_entropy _ (A.unit_columns hv _) hcross hp hc'] at hf
  have hg := TwoBasis.contraction hp hc'
  have hμ := mul_le_mul_of_nonneg_right (sub_le_sub_left hc.2 (1:ℝ))
    (Real.binEntropy_nonneg hp.1 hp.2)
  change (1-μ)*S p (label Prod.fst) ≤ _
  rw [label_entropy,entropy_wire]
  change (1-μ)*(-energy q.pmf / Real.log 2) ≤ -negS (A.flat.state p.pmf) / Real.log 2
  rw [heq,Family.coin_energy,neg_neg,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hμ.trans hg).trans (le_neg.mpr hf))
    (Real.log_nonneg (by norm_num))

theorem classical {μ : ℝ} (hm : μ ∈ Icc (0:ℝ) 1) (ha : a.Peak μ)
    (p : ProbDist L) (h : RegisterLaws p) (x : Input L (Fin 2 × Fin d))
    (q : Wire L) (hq : Register q) :
    (1-μ)*cond p (first a.channel x) q ≤ cond p (second a.channel x) q := by
  obtain ⟨w,r,hr⟩ := h.tagging q hq
  rw [hr,hr,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm,show first a.channel x = (first a.channel id).pull x from rfl,
    show second a.channel x = (second a.channel id).pull x from rfl,entropy_push,entropy_push]
  exact mul_le_mul_of_nonneg_left (a.ordinary hm ha _) (w.nonneg i)

theorem stronger_failure (hd : 3 ≤ d) :
    S ProbDist.uniform (second a.channel id) <
      (1-1/(d:ℝ))*S ProbDist.uniform (label (id : Fin 2 × Fin d → _)) := by
  have he : S ProbDist.uniform (label (id : Fin 2 × Fin d → _)) = 1+log2 d := by
    rw [entropy_wire]
    have hh : average ProbDist.uniform
        (fun x => ((label (id : Fin 2 × Fin d → _)).atLabel x).mat) =
        (Fintype.card (Fin 2 × Fin d):ℂ)⁻¹ • 1 := by
      simp only [average,ProbDist.uniform,one_div,Complex.ofReal_inv,Complex.ofReal_natCast,
        ← Finset.smul_sum]
      exact congrArg _ labels
    rw [hh]
    have hb := mixed_bits (Fin (Fintype.card (Fin 2 × Fin d)))
    rw [Fintype.card_fin] at hb
    erw [hb]
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
      InfoTheory.log2,InfoTheory.log2,Real.log_mul (by norm_num) (by positivity),add_div,
      div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))]
  rw [he,a.output]
  exact high_dimension d hd

open Lean in
run_cmd do
  for n in #[``ordinary,``classical,``stronger_failure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
end
