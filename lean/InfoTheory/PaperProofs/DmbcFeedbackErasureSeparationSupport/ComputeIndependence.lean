import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Bounds
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Gain
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardReduction
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.ProductLaw

/-! Conditional total correlation and mutual conditional independence.
The conditioning alphabet is arbitrary and may itself contain an auxiliary. -/
namespace InfoTheory.PaperProofs.Dmbc
open Bridge Known.Operational ShearerGibbsStability Finset
open scoped Classical
noncomputable section

variable {I Z : Type} [Fintype I] [Fintype Z] {Zp : I → Type} [∀ i, Fintype (Zp i)]

/-- On each positive-mass conditioning event the full conditional mass
is the product of its one-coordinate marginals. -/
def conditionalProduct (μ : ProbDist (Bundle Z Zp)) : Prop :=
  ∀ z, 0 < μ.fst.pmf z → ∀ x, μ.pmf (z,x) / μ.fst.pmf z =
    ∏ i, pushRow (proj i) (fun y => μ.pmf (z,y) / μ.fst.pmf z) (x i)

private def reference (P : ProbDist (∀ i, Zp i)) : ProbDist (∀ i, Zp i) where
  pmf x := ∏ i, (P.map (proj i)).pmf (x i)
  nonneg x := prod_nonneg fun i _ => (P.map (proj i)).nonneg _
  sum_one := by rw [← Fintype.prod_sum]; simp [ProbDist.sum_one]

private lemma supported (P : ProbDist (∀ i, Zp i)) : AbsCont P (reference P) := by
  intro x hx
  by_contra h
  exact (prod_pos (s := univ) (fun i _ =>
    map_mass_positive P (proj i) x ((P.nonneg x).lt_of_ne (Ne.symm h)))).ne' hx

private theorem entropy_row {A : Type} [Fintype A] (P : ProbDist A) :
    rowEnt P.pmf = shannonEntropy P := by
  simp [rowEnt,P.sum_one,shannonEntropy,negPLogP,log2]

/-- The product-law KL identity for an arbitrary finite receiver index type. -/
private theorem tuple_kl (P : ProbDist (∀ i, Zp i)) :
    T (entVec proj P.pmf) = klDivergence P (reference P) := by
  have hs (i : I) : rowEnt (pushRow (proj i) P.pmf) = shannonEntropy (P.map (proj i)) :=
    entropy_row (P.map (proj i))
  simp only [T,entVec,hs,entropy_row]
  rw [kl_eq_log_sub _ _ (supported P)]
  have cross (x : ∀ i, Zp i) : P.pmf x * log2 ((reference P).pmf x) =
      ∑ i, P.pmf x * log2 ((P.map (proj i)).pmf (x i)) := by
    rcases (P.nonneg x).eq_or_lt with h|h
    · simp [← h]
    change P.pmf x * log2 (∏ i, (P.map (proj i)).pmf (proj i x)) = _
    rw [log2, Real.log_prod (fun i _ => (map_mass_positive P (proj i) x h).ne'),
      sum_div,mul_sum]
    rfl
  simp_rw [cross]
  rw [sum_comm (s := univ (α := ∀ i, Zp i))]
  have site (i : I) : (∑ x, P.pmf x * log2 ((P.map (proj i)).pmf (x i))) =
      -shannonEntropy (P.map (proj i)) := by
    let Q := P.map (proj i)
    change (∑ x, P.pmf x * log2 (Q.pmf (proj i x))) = -shannonEntropy Q
    rw [sum_pmf_mul_comp P (proj i) (fun a => log2 (Q.pmf a))]
    exact mass_log_eq_neg_entropy Q
  simp_rw [site]
  rw [sum_neg_distrib]
  ring

variable (μ : ProbDist (Bundle Z Zp))

private def lawAt (z : Z) : ProbDist (∀ i, Zp i) :=
  dmcRow (condChannelOfJoint μ) z

private theorem T_decompose : T (base μ proj) =
    ∑ z, μ.fst.pmf z * klDivergence (lawAt μ z) (reference (lawAt μ z)) := by
  have scale (z : Z) : entVec proj (fun x => μ.pmf (z,x)) =
      μ.fst.pmf z • entVec proj (lawAt μ z).pmf := by
    have he : (fun x => μ.pmf (z,x)) = μ.fst.pmf z • (lawAt μ z).pmf :=
      funext fun x => (condChannelOfJoint_mul μ z x).symm
    rw [he,entVec_smul _ _ (μ.fst.nonneg _) _ (lawAt μ z).nonneg]
  simp only [base,scale,← tuple_kl,T,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,
    Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm]

theorem T_base_nonneg : 0 ≤ T (base μ proj) := by
  rw [T_decompose]
  exact sum_nonneg fun z _ => mul_nonneg (μ.fst.nonneg z)
    (klDivergence_nonneg _ _ (supported _))

theorem T_base_zero_iff : T (base μ proj) = 0 ↔ conditionalProduct μ := by
  have hg (z : Z) (hz : 0 < μ.fst.pmf z) :
      (lawAt μ z).pmf = fun y => μ.pmf (z,y) / μ.fst.pmf z := by
    funext y
    exact (eq_div_iff hz.ne').mpr ((mul_comm _ _).trans (condChannelOfJoint_mul μ z y))
  have he (z : Z) (hz : 0 < μ.fst.pmf z) :
      klDivergence (lawAt μ z) (reference (lawAt μ z)) = 0 ↔
      ∀ x, μ.pmf (z,x) / μ.fst.pmf z =
        ∏ i, pushRow (proj i) (fun y => μ.pmf (z,y) / μ.fst.pmf z) (x i) := by
    rw [klDivergence_eq_zero_iff _ _ (supported _),← hg z hz]
    constructor
    · intro h x
      rw [← show (lawAt μ z).pmf x = _ from congrFun (hg z hz) x]
      exact congrArg (fun P => P.pmf x) h
    intro h
    exact probDist_eq_of_pmf fun x => (congrFun (hg z hz) x).trans (h x)
  rw [T_decompose,sum_eq_zero_iff_of_nonneg (fun z _ => mul_nonneg (μ.fst.nonneg z)
    (klDivergence_nonneg _ _ (supported _)))]
  constructor
  · intro h z hz
    exact (he z hz).mp ((mul_eq_zero.mp (h z (mem_univ z))).resolve_left hz.ne')
  intro h z _
  rcases (μ.fst.nonneg z).eq_or_lt with h0|hz
  · rw [← h0,zero_mul]
  rw [(he z hz).mpr (h z hz),mul_zero]

variable {U : Type} [Fintype U] (K : Z → (∀ i, Zp i) → U → ℝ) (hK : Valid K)

/-- Re-index the joint noise and auxiliary so the conditioning variable is (U,Z₀). -/
def conditionedJoint (μ : ProbDist (Bundle Z Zp))
    (K : Z → (∀ i, Zp i) → U → ℝ) (hK : Valid K) : ProbDist (Bundle (U × Z) Zp) where
  pmf a := μ.pmf (a.1.2,a.2) * K a.1.2 a.2 a.1.1
  nonneg a := mul_nonneg (μ.nonneg _) ((hK _ _).1 _)
  sum_one := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
    have he := μ.sum_one
    rw [Fintype.sum_prod_type] at he
    refine Eq.trans (sum_congr rfl fun z _ => ?_) he
    rw [sum_comm]
    simp [← mul_sum,fun x => (hK z x).2]

theorem residual_eq_base :
    residual μ proj K = base (conditionedJoint μ K hK) proj := by
  rw [base,Fintype.sum_prod_type,sum_comm]
  rfl

theorem T_residual_zero_iff :
    T (residual μ proj K) = 0 ↔ conditionalProduct (conditionedJoint μ K hK) := by
  rw [residual_eq_base μ K hK,T_base_zero_iff]

theorem T_base_positive_iff : 0 < T (base μ proj) ↔ ¬ conditionalProduct μ := by
  rw [← T_base_zero_iff]
  exact (T_base_nonneg μ).lt_iff_ne.trans ne_comm

theorem gain_saturated_iff :
    T (gains μ proj K) = T (base μ proj) ↔ conditionalProduct (conditionedJoint μ K hK) := by
  rw [← T_residual_zero_iff]
  simp only [T,gains,Prod.snd_sub,Prod.fst_sub,Pi.sub_apply,sum_sub_distrib]
  constructor <;> intro h <;> linarith

theorem wyner_as_product_inf :
    wyner (auxSet μ) (T (base μ proj)) = sInf {r | ∃ (V : Type) (_ : Fintype V)
        (L : Z → (∀ i, Zp i) → V → ℝ) (hL : Valid L),
        conditionalProduct (conditionedJoint μ L hL) ∧ (gains μ proj L).1 = r} := by
  unfold wyner
  congr 1
  ext r
  constructor
  · rintro ⟨a,⟨⟨V,inst,L,hL,rfl⟩,hs⟩,rfl⟩
    exact ⟨V,inst,L,hL,(gain_saturated_iff μ L hL).mp hs,rfl⟩
  rintro ⟨V,inst,L,hL,h,rfl⟩
  exact ⟨_,⟨⟨V,inst,L,hL,rfl⟩,(gain_saturated_iff μ L hL).mpr h⟩,rfl⟩

end

run_cmd do
  for result in #[``T_base_nonneg, ``T_base_zero_iff, ``T_residual_zero_iff, ``T_base_positive_iff, ``wyner_as_product_inf] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc

