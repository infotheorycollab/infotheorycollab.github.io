import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.DirectedEstimate
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExpurgateRows
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.OneBitSuffix
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExpurgateEnsemble
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellTail

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m k K : ℕ}
open scoped Classical

def clippedDirection (p q d lo L : ℝ) (l : ℕ) (G : RivalRule m K)
    (i j : Fin K) (Y : Fin K → Word m) :=
  if (wordDistance (Y i) (Y j):ℝ) < m*(d-lo) then 1
  else L * prefixAffinity p (Y i) (Y j) *
    (exp (-(l:ℝ)*bscB p) + sqrt (rivalError p q Y (G Y) i j))

def clippedEnvelope (p d lo hi L V : ℝ) (l : ℕ) (u : Word m) :=
  if wordWeight u < m*(d-lo) then 1 else L*distanceWeight p u *
    (exp (-(l:ℝ)*bscB p) + if shell d lo hi u then sqrt V else 1)

theorem clipped_pair {p q L : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hL : 0 < L) (d lo : ℝ) (l : ℕ) (G : RivalRule m K) {i j : Fin K}
    (hij : i < j) (Y : Fin K → Word m) :
    clipped p q L (oneBitEncoder l Y (G Y)) i j ≤
      clippedDirection p q d lo L l G i j Y + clippedDirection p q d lo L l G j i Y := by
  have hw : wordDistance (Y j) (Y i) = wordDistance (Y i) (Y j) := by
    refine Finset.sum_congr rfl ?_
    intro t _
    cases Y i t <;> cases Y j t <;> decide
  unfold clipped clippedDirection prefixAffinity
  rw [ite_eq_right hij.ne',hw]
  split
  · exact (min_le_left _ _).trans (by norm_num)
  · refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
      (oneBit_overlap hp hq Y (G Y) hij l) hL.le).trans_eq ?_)
    ring

theorem clipped_direction_mean {p q d lo hi ρ L : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hd : 0 < d ∧ d < 1/2) (hr : 0 < ρ ∧ ρ ≤ 1)
    (hL : 0 < L) (l : ℕ) {G : RivalRule m (k+2)} (hG : GlobalML (idPlus p q) d lo hi G)
    {i j : Fin (k+2)} (hne : i ≠ j) :
    iidMean (clippedDirection p q d lo L l G i j) ≤
      wordMean (m:=m) (clippedEnvelope p d lo hi L (shellBound m k (idPlus p q) d lo hi ρ) l) := by
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hne.symm
  apply pair_estimate i t
  intro x y
  simp only [clippedDirection,fixPair_left,fixPair_right,clippedEnvelope,distanceWeight,
    mismatch_weight,prefixAffinity]
  split
  · simp only [iid_const,le_refl]
  · rw [iid_mul,iid_add,iid_const]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_right
    split
    · exact conditional_rival hp hq hd hr hG i t ‹_›
    · refine le_trans (iid_mono (g:=fun _ => 1) ?_) (iid_const _).le
      intro X
      have h := (rival_bounds ⟨hp.1.le,by linarith [hp.2]⟩ ⟨hq.1,by linarith [hq.2]⟩
        (fixPair i t x y X) (G (fixPair i t x y X)) i (i.succAbove t)).2
      exact sqrt_le_iff.mpr ⟨zero_le_one,by simpa using h⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``clipped_pair,``clipped_direction_mean] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

theorem expurgated_prefix {p q d lo hi ρ L : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hd : 0 < d ∧ d < 1/2) (hr : 0 < ρ ∧ ρ ≤ 1)
    (hL : 0 < L) {m l k M : ℕ} (hK : k+2 = 2*M) (hM : 0 < M)
    (h : ∀ u : Word m, ((k:ℝ)+2) * (2 * (((2:ℝ)^m)⁻¹ *
      clippedEnvelope p d lo hi L (shellBound m k (idPlus p q) d lo hi ρ) l u)) ≤
      (1/2)*rowProduct (1-d) d u) :
    maximalCode p q (m+l) M L⁻¹ := by
  let V := shellBound m k (idPlus p q) d lo hi ρ
  let C := wordMean (m:=m) (clippedEnvelope p d lo hi L V l)
  have hC : 0 ≤ C := by
    refine Finset.sum_nonneg fun _ _ => ?_
    unfold clippedEnvelope distanceWeight
    split_ifs <;> positivity
  have hc : ((k+2:ℕ):ℝ)*(2*C) ≤ 1/2 := by
    have ht := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => h u)
    simp only [← Finset.mul_sum,row_mass,mul_one] at ht
    push_cast
    unfold C wordMean
    rw [← Finset.mul_sum]
    exact ht
  obtain ⟨G,hG⟩ := global_ml_exists m k (idPlus p q) d lo hi
  refine expurgate_ensemble p q hK hM (fun Y => oneBitEncoder l Y (G Y)) hL
    (by positivity) hc ?_
  intro i j hij
  have h₁ : iidMean (clippedDirection p q d lo L l G i j) ≤ C :=
    clipped_direction_mean hp hq hd hr hL l hG hij.ne
  have h₂ : iidMean (clippedDirection p q d lo L l G j i) ≤ C :=
    clipped_direction_mean hp hq hd hr hL l hG hij.ne'
  refine (iid_mono (clipped_pair (p:=p) (q:=q) ⟨hp.1,by linarith [hp.2]⟩
    ⟨hq.1,by linarith [hq.2]⟩ hL d lo l G hij)).trans ?_
  rw [iid_add,two_mul]
  exact add_le_add h₁ h₂

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``expurgated_prefix
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "expurgated_prefix depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
