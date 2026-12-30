import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureEntropy
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.Signs

/-! The conditional entropy step of Lemma 4 for binary outputs. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known.Operational Finset
noncomputable section

variable {U : Type*} [Fintype U] (P : ProbDist (U × Bool))

/-- Conditional output law, with an arbitrary fair law on null contexts. -/
def conditionalBit (u : U) : ProbDist Bool :=
  if h : P.fst.pmf u = 0 then ProbDist.uniform else
    { pmf := fun b => P.pmf (u,b) / P.fst.pmf u
      nonneg := fun b => div_nonneg (P.nonneg _) (P.fst.nonneg u)
      sum_one := by
        rw [← sum_div]
        exact div_self h }

theorem conditionalBit_mass (u : U) (b : Bool) :
    P.fst.pmf u * (conditionalBit P u).pmf b = P.pmf (u,b) := by
  by_cases h : P.fst.pmf u = 0
  · have hle : P.pmf (u,b) ≤ P.fst.pmf u :=
      single_le_sum (f := fun a => P.pmf (u,a)) (fun a _ => P.nonneg _) (mem_univ b)
    rw [h, zero_mul]
    exact le_antisymm (P.nonneg _) (hle.trans_eq h)
  · simp only [conditionalBit, dif_neg h, mul_div_cancel₀ _ h]

def outputGap := Real.log 2 - Real.log 2 * (shannonEntropy P - shannonEntropy P.fst)

/-- Exact conditional entropy deficit and its Pinsker lower bound. -/
theorem outputGap_conditional :
    outputGap P = ∑ u, P.fst.pmf u * deficit (meanSign (conditionalBit P u)) ∧
    (∑ u, P.fst.pmf u * (meanSign (conditionalBit P u))^2 / 2) ≤ outputGap P := by
  let W : DMC U Bool := ⟨fun u => (conditionalBit P u).pmf,
    fun u => (conditionalBit P u).nonneg, fun u => (conditionalBit P u).sum_one⟩
  have he : W.joint P.fst = P := by
    apply probDist_eq_of_pmf
    rintro ⟨u,b⟩
    exact conditionalBit_mass P u b
  have hh := dmc_joint_shannonEntropy W P.fst
  rw [he] at hh
  have hgap : outputGap P = ∑ u, P.fst.pmf u * deficit (meanSign (conditionalBit P u)) := by
    unfold outputGap
    rw [hh, add_sub_cancel_left]
    simp_rw [(bool_deficit _).1, mul_sub]
    rw [sum_sub_distrib, ← sum_mul, P.fst.sum_one, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    change Real.log 2 * (P.fst.pmf u * shannonEntropy (conditionalBit P u)) = _
    ring
  refine ⟨hgap, ?_⟩
  rw [hgap]
  refine sum_le_sum fun u _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (bool_deficit _).2.1 (P.fst.nonneg _)

/-- Variational form for an arbitrary real predictor, without division
by a variance. The predictor need not lie in the interval [-1,1]. -/
theorem outputGap_predictor (f : U → ℝ) :
    (∑ z, P.pmf z * (spin z.2 * f z.1 - (f z.1)^2/2)) ≤ outputGap P := by
  rw [Fintype.sum_prod_type]
  apply le_trans _ (outputGap_conditional P).2
  refine sum_le_sum fun u _ => ?_
  have h := (conditionalBit P u).sum_one
  rw [Fintype.sum_bool] at h
  rw [Fintype.sum_bool, ← conditionalBit_mass P u true, ← conditionalBit_mass P u false]
  simp only [spin, Bool.false_eq_true, ite_false, ite_true, meanSign]
  rw [show (conditionalBit P u).pmf false = 1 - (conditionalBit P u).pmf true by linarith]
  linarith only [mul_nonneg (P.fst.nonneg u)
    (sq_nonneg (1 - 2*(conditionalBit P u).pmf true - f u))]

/-- A BSC window of K past outputs and a fresh binary output. -/
def bscWindow {K : ℕ} (Q : ProbDist (Fin (K+1) → Bool))
    (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : ProbDist ((Fin K → Bool) × Bool) :=
  (((InfoTheory.bsc p hp hu).power (K+1)).joint Q).snd.map
    (fun y => (fun i : Fin K => y i.castSucc, y (Fin.last K)))

theorem bscWindow_gap {K : ℕ} (Q : ProbDist (Fin (K+1) → Bool))
    (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    let Y := (((InfoTheory.bsc p hp hu).power (K+1)).joint Q).snd
    let W := bscWindow Q p hp hu
    (∑ u, W.fst.pmf u * (meanSign (conditionalBit W u))^2 / 2) ≤
      Real.log 2 - Real.log 2 * (shannonEntropy Y - shannonEntropy W.fst) := by
  intro Y W
  have he : shannonEntropy W = shannonEntropy Y := by
    apply shannonEntropy_map_of_injective
    intro x y h
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact congrArg Prod.snd h
    · exact congrFun (congrArg Prod.fst h) j
  rw [← he]
  exact (outputGap_conditional W).2

end
run_cmd do
  for result in #[``conditionalBit_mass, ``outputGap_conditional, ``outputGap_predictor,
      ``bscWindow_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
