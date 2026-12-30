import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveCosts

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

open InfoTheory.Bridge

lemma negp (p : ℝ) (h : 0 ≤ p) : negPLogP p = -p*log2 p := by
  rcases h.eq_or_lt with h|h
  · simp [← h,negPLogP]
  simp [negPLogP,not_le.mpr h]

lemma mul_entropy {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    negPLogP (u*v) = u*negPLogP v + v*negPLogP u := by
  rw [negp _ (mul_nonneg hu hv),negp _ hu,negp _ hv]
  rcases hu.eq_or_lt with hu|hu
  · simp [← hu]
  rcases hv.eq_or_lt with hv|hv
  · simp [← hv]
  simp only [log2,Real.log_mul hu.ne' hv.ne']
  ring

lemma cell_entropy (P : Post) (i : Cell) :
    (∑ x, negPLogP ((law (atom P)).pmf (x,i))) =
    negPLogP (w P i) + w P i * binaryEntropy (pr P i) := by
  change (∑ x, negPLogP (w P i * postProb P x i)) = _
  rw [Fintype.sum_bool, binaryEntropy]
  have h := w_nonneg P i
  have hp := pr_lo P i
  have hm := sub_nonneg.mpr (pr_hi P i)
  cases he : y i <;> simp [postProb,he,mul_entropy h hp,mul_entropy h hm] <;> ring

theorem conditional_entropy (P : Post) :
    given (law (atom P)) src Prod.snd = av P (fun i => binaryEntropy (pr P i)) := by
  have he : H (law (atom P)) (pair src Prod.snd) = shannonEntropy (law (atom P)) :=
    shannonEntropy_map_equiv (Equiv.refl _) _
  rw [given,he,H,output_law,shannonEntropy,Fintype.sum_prod_type_right]
  simp_rw [cell_entropy]
  rw [Finset.sum_add_distrib]
  change _ + _ - ∑ i, negPLogP (w P i) = _
  rw [add_sub_cancel_left]
  rfl

lemma kl_cell {m d : ℝ} (h : 0 ≤ m) (h' : m ≤ 1) (hd : 0 < d) (hd' : d < 1) :
    binaryKL d (m-d) = binaryEntropy d - binaryEntropy m + slope d*(m-d) := by
  have h₁ : ∀ r : ℝ, 0 ≤ r → ∀ u : ℝ, 0 < u →
      r*log2 (r/u) = -negPLogP r-r*log2 u := by
    intro r hr u hu
    rw [negp _ hr]
    rcases hr.eq_or_lt with hr|hr
    · simp [← hr]
    rw [log2,log2,log2,Real.log_div hr.ne' hu.ne']
    ring
  have h₂ := sub_pos.mpr hd'
  rw [binaryKL, add_sub_cancel, show 1-d-(m-d) = 1-m by ring, h₁ m h _ hd,
    h₁ _ (sub_nonneg.mpr h') _ h₂, binaryEntropy, binaryEntropy, negp d hd.le,
    negp _ h₂.le, slope]
  simp only [log2,Real.log_div h₂.ne' hd.ne']
  ring

theorem budget {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (P : Post) :
    binaryEntropy d - given (law (atom P)) src Prod.snd =
      z d P - slope d * av P (e d P) := by
  rw [conditional_entropy,z]
  simp_rw [e,kl_cell (pr_lo P _) (pr_hi P _) hd (by linarith : d < 1)]
  rw [av_add,av_sub,av_const,av_mul]
  unfold e
  ring

lemma side_mi (P : Post) :
    H (law (atom P)) fst + H (law (atom P)) snd - H (law (atom P)) (pair fst snd) =
      mutualInfo (R P) := by
  have h : R P = (law (atom P)).map (pair fst snd) := by
    rw [R,← output_law,map_comp_eq]; rfl
  have he : (R P).map Prod.fst = (R P).fst := by
    apply Tensor.law_ext
    intro i
    simp [ProbDist.map,ProbDist.fst,Fintype.sum_prod_type,Fintype.sum_bool]
    <;> cases i <;> simp
  have hf : (R P).map Prod.snd = (R P).snd := by
    apply Tensor.law_ext
    intro i
    simp [ProbDist.map,ProbDist.snd,Fintype.sum_prod_type,Fintype.sum_bool]
    <;> cases i <;> simp
  rw [mutualInfo,← he,← hf,h,map_comp_eq,map_comp_eq]
  rfl

lemma src_entropy (P : Post) :
    H (law (atom P)) src = binaryEntropy (1/2+X P) := by
  have h := ((law (atom P)).map src).sum_one
  rw [Fintype.sum_bool,x_prob] at h
  rw [H,shannonEntropy,Fintype.sum_bool,x_prob,binaryEntropy]
  congr 2
  linarith

theorem slack_eq {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (P : Post) :
    slack d (atom P) = J d P := by
  rw [slack,center_cost d, J, ← side_mi, ← src_entropy]
  simp [costs, fair_entropy]
  linarith [budget hd hd' P]

open Lean in
run_cmd do
  for n in #[``conditional_entropy, ``budget, ``side_mi, ``src_entropy, ``slack_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
