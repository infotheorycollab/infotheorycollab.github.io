import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Foundations

/-! Discrete sources. Shannon entropy is taken as the supremum over finite
partitions. All expressions below are upper bounds, so they also cover
countable alphabets without a finite entropy assumption. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Discrete
open InfoTheory.Bridge Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 800000
variable {Ω A B X : Type} [Fintype A] [Fintype B]

structure Law (Ω : Type) where
  p : Set Ω → ℝ
  nonneg : ∀ e,0 ≤ p e
  one : p Set.univ = 1
  zero : p ∅ = 0
  partition : ∀ {I : Type} [Countable I] (f : Ω → I) (e : Set Ω),
    HasSum (fun i => p {w | f w=i ∧ w ∈ e}) (p e)

namespace Law
variable (μ : Law Ω)

lemma sum (f : Ω → A) (e : Set Ω) : ∑ a,μ.p {w | f w=a ∧ w ∈ e} = μ.p e :=
  (hasSum_fintype _).unique (μ.partition f e)

def dist (f : Ω → A) : ProbDist A where
  pmf a := μ.p {w | f w=a}
  nonneg _ := μ.nonneg _
  sum_one := by simpa [μ.one] using μ.sum f Set.univ

def EntropyLe (Y : Ω → X) (H : ℝ) := ∀ (C : Type) [Fintype C] (f : X → C),
  shannonEntropy (μ.dist (f ∘ Y)) ≤ H

def cond {e : Set Ω} (he : 0 < μ.p e) (f : Ω → A) : ProbDist A where
  pmf a := μ.p {w | f w=a ∧ w ∈ e}/μ.p e
  nonneg _ := div_nonneg (μ.nonneg _) he.le
  sum_one := by rw [← Finset.sum_div,μ.sum,div_self he.ne']

lemma cond_map {e : Set Ω} (he : 0 < μ.p e) (f : Ω → A) (g : A → B) :
    (μ.cond he f).map g = μ.cond he (g ∘ f) := by
  classical
  apply probDist_ext;intro b
  simp only [ProbDist.map,cond]
  rw [← μ.sum f {w | (g ∘ f) w=b ∧ w ∈ e},Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g a = b
  · rw [if_pos h];congr 2;ext w;simp only [Set.mem_setOf_eq,Function.comp_apply];grind
  rw [if_neg h,show {w | f w=a ∧ w ∈ {w | (g ∘ f) w=b ∧ w ∈ e}} = ∅ by
    ext w;simp only [Set.mem_setOf_eq,Function.comp_apply,Set.notMem_empty];grind,μ.zero,zero_div]

lemma cond_le {e : Set Ω} (he : 0 < μ.p e) (f : Ω → A) (g : A → B) (h : Ω → B)
    (hh : ∀ w ∈ e,g (f w)=h w) :
    shannonEntropy (μ.cond he h) ≤ shannonEntropy (μ.cond he f) := by
  have hm : (μ.cond he f).map g = μ.cond he h := by
    rw [μ.cond_map];apply probDist_ext;intro b
    simp only [cond];congr 2;ext w;simp only [Set.mem_setOf_eq,Function.comp_apply];grind
  rw [← hm];exact shannonEntropy_map_le _ _

lemma gibbs (P Q : ProbDist A) (h : AbsCont P Q) :
    shannonEntropy P ≤ ∑ a,P.pmf a * (-log2 (Q.pmf a)) := by
  have hkl := klDivergence_nonneg P Q h
  suffices he : shannonEntropy P + klDivergence P Q = ∑ a,P.pmf a * (-log2 (Q.pmf a)) by linarith
  unfold shannonEntropy klDivergence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : P.pmf a ≤ 0
  · simp [le_antisymm hp (P.nonneg _),negPLogP]
  have hp' := (lt_of_not_ge hp).ne'
  have hq : Q.pmf a ≠ 0 := fun hq => hp' (h _ hq)
  simp only [negPLogP,if_neg hp,log2,Real.log_div hp' hq]
  ring

variable [Countable X] (x : Ω → X) (hx : ∀ i,0 < μ.p {w | x w=i})

lemma masses : HasSum (fun i => μ.p {w | x w=i}) 1 := by
  simpa [μ.one] using μ.partition x Set.univ

lemma selected (s : Finset X) (f : Ω → A) :
    ∑ i ∈ s,μ.p {w | x w=i} * shannonEntropy (μ.cond (hx i) f) ≤
    shannonEntropy (μ.dist f) := by
  let Q := μ.dist f
  have le (t : Finset X) (a : A) :
      ∑ i ∈ t,μ.p {w | x w=i} * (μ.cond (hx i) f).pmf a ≤ Q.pmf a := by
    have ht := μ.partition x {w | f w=a}
    have he := ht.summable.sum_le_tsum t (fun _ _ => μ.nonneg _)
    rw [ht.tsum_eq] at he
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) he
    simp only [cond,Set.mem_setOf_eq,mul_div_cancel₀ _ (hx i).ne']
    congr 1;ext w;exact and_comm
  have hac (i : X) : AbsCont (μ.cond (hx i) f) Q := by
    intro a ha
    have ht := le {i} a
    rw [Finset.sum_singleton,ha] at ht
    exact le_antisymm (nonpos_of_mul_nonpos_right ht (hx i)) (ProbDist.nonneg _ _)
  refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (gibbs _ _ (hac i)) (hx i).le) ?_
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  unfold shannonEntropy
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_mul]
  have hn : 0 ≤ -log2 (Q.pmf a) :=
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (Q.nonneg _) (pmf_le_one _ _)) (Real.log_nonneg (by norm_num)))
  refine (mul_le_mul_of_nonneg_right (le s a) hn).trans_eq ?_
  change _ = negPLogP (Q.pmf a)
  by_cases h : Q.pmf a ≤ 0
  · simp [le_antisymm h (Q.nonneg _),negPLogP]
  simp [negPLogP,h]

/-- Coarsen Y by its finite vector of decodings at the selected atoms.
The decoding outside the indicated atom can be arbitrary. -/
lemma bound {Z : Type} (Y : Ω → Z) (H : ℝ) (hY : μ.EntropyLe Y H)
    (f : X → Ω → A) (D : X → Z → A) (hD : ∀ i w,x w=i → D i (Y w) = f i w)
    (s : Finset X) :
    ∑ i ∈ s,μ.p {w | x w=i} * shannonEntropy (μ.cond (hx i) (f i)) ≤ H := by
  classical
  let g (z : Z) (i : s) := D i.val z
  refine le_trans ?_ ((μ.selected x hx s (g ∘ Y)).trans (hY _ g))
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (μ.cond_le (hx i) _ (fun v : s → A => v ⟨i,hi⟩) _ (hD i)) (hx i).le

lemma lower {Z : Type} (Y : Ω → Z) (H : ℝ) (hY : μ.EntropyLe Y H)
    (f : X → Ω → A) (D : X → Z → A) (hD : ∀ i w,x w=i → D i (Y w) = f i w)
    (b : ℝ) (hb : ∀ i, b ≤ shannonEntropy (μ.cond (hx i) (f i))) : b ≤ H := by
  have ht : Tendsto (fun s : Finset X => (∑ i ∈ s,μ.p {w | x w=i}) * b)
      atTop (𝓝 (1*b)) := (μ.masses x).mul_const b
  rw [one_mul] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun s => ?_)
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hx i).le).trans
    (μ.bound x hx Y H hY f D hD s)

end Law
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Discrete
