import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Syndrome
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Selection

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open Finset
namespace Nested

variable {F G K L : Type} [Field F] [Fintype G] [AddCommGroup G] [Module F G]
  [Fintype K] [AddCommGroup K] [Module F K] [Fintype L] [AddCommGroup L] [Module F L]
  [Fintype (Checks F G K L)]

def score (N : ProbDist G) (T : Finset G) (A : Checks F G K L) (e : G) :=
  ∑ z,N.pmf z * hit T A (e+z)

lemma score_mem (N : ProbDist G) (T : Finset G) (A : Checks F G K L) (e : G) :
    score N T A e ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun z _ => mul_nonneg (N.nonneg z) (by unfold hit;split <;> norm_num)
  conv_rhs => rw [← N.sum_one]
  exact sum_le_sum fun z _ => mul_le_of_le_one_right (N.nonneg z) (by unfold hit;split <;> norm_num)

def retained (N : ProbDist G) (T : Finset G) (e : G) :=
  ∑ z, N.pmf z * (if e+z ∈ T then 1 else (0:ℝ))

lemma retained_mem (N : ProbDist G) (T : Finset G) (e : G) :
    retained N T e ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun z _ => mul_nonneg (N.nonneg z) (by split <;> norm_num)
  conv_rhs => rw [← N.sum_one]
  exact sum_le_sum fun z _ => mul_le_of_le_one_right (N.nonneg z) (by split <;> norm_num)

lemma score_mean (N : ProbDist G) (T : Finset G) (e : G) :
    Fintype.card (Checks F G K L) * (retained N T e -
      (T.card:ℝ)/Fintype.card (K × L)) ≤
      ∑ A : Checks F G K L, score N T A e := by
  let d := (T.card:ℝ)/Fintype.card (K × L)
  let m := (Fintype.card (Checks F G K L):ℝ)
  have hp : 0 ≤ d := by unfold d;positivity
  have hm : 0 ≤ m := by unfold m;positivity
  have h (z : G) : N.pmf z * (m * ((if e+z ∈ T then 1 else 0)-d)) ≤
      ∑ A : Checks F G K L, N.pmf z * hit T A (e+z) := by
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (N.nonneg z)
    split
    next h => exact hit_many T h
    next h =>
      exact (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr hp)).trans
        (sum_nonneg fun _ _ => by unfold hit;split <;> norm_num)
  unfold score
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum fun z _ => h z)
  simp_rw [mul_left_comm (N.pmf _) m,← mul_sum,mul_sub,sum_sub_distrib,← sum_mul,N.sum_one,one_mul]
  unfold m d retained
  linarith

def merit (p : G → ℝ) (N : ProbDist G) (T : Finset G) (A : Checks F G K L) :=
  2 * (∑ e,p e * score N T A e) - collision p (pre A)

theorem find_checks (p : G → ℝ) (N : ProbDist G) (T : Finset G)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i,p i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i, p i * (Fintype.card K - 1 : ℝ) ≤ δ)
    (ht : (T.card:ℝ)/Fintype.card (K × L) ≤ δ)
    (hg : 1-2*δ ≤ ∑ e,p e * retained N T e) :
    ∃ A : Checks F G K L, 1-7*δ ≤ merit p N T A := by
  let m := (Fintype.card (Checks F G K L):ℝ)
  have hm : 0 < m := by unfold m;positivity
  have h₁ : m * (1-3*δ) ≤ ∑ A : Checks F G K L, ∑ e, p e * score N T A e := by
    rw [sum_comm]
    have e (i : G) := mul_le_mul_of_nonneg_left
      (score_mean (F:=F) (K:=K) (L:=L) N T i) (hp i)
    simp_rw [← mul_sum]
    refine le_trans ?_ (sum_le_sum fun i _ => e i)
    unfold m
    simp_rw [mul_left_comm (p _) (Fintype.card (Checks F G K L):ℝ),← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
    linarith [mul_le_of_le_one_left
      (show 0 ≤ (T.card:ℝ)/Fintype.card (K × L) by positivity) hs]
  have h₂ := collision_bound (F:=F) (L:=L) p hp hs hδ hf
  obtain ⟨A,_,ha⟩ := exists_max_image univ (merit (F:=F) (K:=K) (L:=L) p N T) univ_nonempty
  have h₃ := sum_le_sum ha
  rw [sum_const,card_univ,nsmul_eq_mul] at h₃
  unfold merit at h₃
  rw [sum_sub_distrib,← mul_sum] at h₃
  refine ⟨A,le_of_mul_le_mul_left ?_ hm⟩
  unfold merit
  unfold m at *
  linarith

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.score_mean, ``Nested.find_checks] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
