import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WalshKL

/-! Lemma 3(f). A natural-log KL bound and exact covariance
factorization for a pair of binary signs. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

lemma kl_centered_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (he : q = 0 → p = 0) :
    Real.log 2*(if p ≤ 0 then 0 else p*log2 (p/q)) ≤ (p-q)^2/q+(p-q) := by
  rcases hq.eq_or_lt with h|h
  · simp [he h.symm,← h]
  rcases hp.eq_or_lt with ha|ha
  · rw [← ha,if_pos le_rfl]
    field_simp <;> nlinarith
  rw [if_neg (not_le.mpr ha),log2,mul_left_comm,mul_div_cancel₀ _
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha h)) hp).trans_eq
  field_simp
  ring

lemma kl_centered_bound {A : Type} [Fintype A] (P Q : ProbDist A) (he : AbsCont P Q) :
    Real.log 2 * klDivergence P Q ≤ ∑ x, (P.pmf x-Q.pmf x)^2/Q.pmf x := by
  rw [klDivergence,mul_sum]
  apply (sum_le_sum (fun x _ => kl_centered_term (P.nonneg x) (Q.nonneg x) (he x))).trans_eq
  rw [sum_add_distrib,sum_sub_distrib,P.sum_one,Q.sum_one,sub_self,add_zero]

def signVar (P : ProbDist Bool) := 1-(meanSign P)^2
def signCov (P : ProbDist (Bool × Bool)) :=
  av P (fun z => spin z.1*spin z.2)-meanSign P.fst*meanSign P.snd

lemma sign_variance (P : ProbDist Bool) :
    signVar P = 4*P.pmf true*P.pmf false ∧
    signVar P = av P (fun b => spin b^2)-(av P spin)^2 := by
  have hs := P.sum_one
  rw [Fintype.sum_bool] at hs
  simp [av,spin,signVar,meanSign]
  rw [show P.pmf false = 1-P.pmf true by linarith]
  constructor <;> ring

lemma sign_covariance (P : ProbDist (Bool × Bool)) :
    signCov P = av P (fun z => spin z.1*spin z.2)-
      av P (fun z => spin z.1)*av P (fun z => spin z.2) := by
  have h1 : av P (fun z => spin z.1) = meanSign P.fst := by
    have ht := P.sum_one
    simp [av,spin,ProbDist.fst,meanSign,Fintype.sum_prod_type] at ht ⊢
    linarith
  have h2 : av P (fun z => spin z.2) = meanSign P.snd := by
    have ht := P.sum_one
    simp [av,spin,ProbDist.snd,meanSign,Fintype.sum_prod_type] at ht ⊢
    linarith
  rw [h1,h2,signCov]

lemma centered_binary (P : ProbDist (Bool × Bool)) (z : Bool × Bool) :
    (P.pmf z-(P.fst.prod P.snd).pmf z)^2 = (signCov P/4)^2 := by
  have hs := P.sum_one
  rw [Fintype.sum_prod_type] at hs
  simp only [Fintype.sum_bool] at hs
  have hf := P.fst.sum_one
  have hg := P.snd.sum_one
  rw [Fintype.sum_bool] at hf hg
  have he : signCov P/4 = P.pmf (true,true)-P.fst.pmf true*P.snd.pmf true := by
    simp [signCov,av,spin,meanSign,ProbDist.fst,ProbDist.snd,Fintype.sum_prod_type]
    linarith only [hs]
  rw [he]
  rcases z with ⟨a,b⟩
  change (P.pmf (a,b)-P.fst.pmf a*P.snd.pmf b)^2 = _
  cases a <;> cases b <;> try rfl
  all_goals
    simp only [show P.fst.pmf false = 1-P.fst.pmf true by linarith,
      show P.snd.pmf false = 1-P.snd.pmf true by linarith]
    simp only [ProbDist.fst,ProbDist.snd,Fintype.sum_bool]
  all_goals
    apply (sq_eq_sq_iff_eq_or_eq_neg).mpr
    first | left; linarith only [hs] | right; linarith only [hs]

end
run_cmd do
  for result in #[``kl_centered_term, ``kl_centered_bound, ``sign_variance, ``sign_covariance,
      ``centered_binary] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
