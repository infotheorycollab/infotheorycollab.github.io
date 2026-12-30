import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CouplingMinima
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BinaryPair

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
open Real

def atomKL (x y : ℝ) := x * log (x/y)

theorem atomKL_sub (x : ℝ) {y : ℝ} (hy : 0 < y) :
    atomKL x y = x * log x - x * log y := by
  by_cases h : x = 0
  · simp [atomKL, h]
  rw [atomKL, log_div h hy.ne', mul_sub]

theorem atomKL_mul (x z : ℝ) {y w : ℝ} (hy : 0 < y) (hw : 0 < w) :
    atomKL (x*z) (y*w) = z * atomKL x y + x * atomKL z w := by
  by_cases h : x = 0
  · simp [atomKL,h]
  by_cases hz : z = 0
  · simp [atomKL,hz]
  rw [atomKL_sub _ (mul_pos hy hw),atomKL_sub _ hy,atomKL_sub _ hw,
    log_mul h hz, log_mul hy.ne' hw.ne']
  ring

theorem atomKL_mid {x z y : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : 0 < y) :
    atomKL ((x+z)/2) y ≤ (atomKL x y + atomKL z y)/2 := by
  have h := convexOn_mul_log.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hz)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1 : ℝ)/2 + 1/2 = 1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [atomKL_sub _ hy, atomKL_sub _ hy, atomKL_sub _ hy,
    show (x+z)/2 = 1/2*x+1/2*z by ring]
  linarith only [h]

theorem bernCost_atoms (x : ℝ) {y : ℝ} (hy : 0 < y ∧ y < 1) :
    bernCost x y = atomKL x y + atomKL (1-x) (1-y) := by
  rw [atomKL_sub _ hy.1,atomKL_sub _ (sub_pos.mpr hy.2)]
  rfl

theorem fiber_chain (u m : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w ∧ w < 1) :
    atomKL (u*((1+m)/2)) (v*w) + atomKL (u*((1-m)/2)) (v*(1-w)) =
      atomKL u v + u * bernCost ((1+m)/2) w := by
  rw [atomKL_mul _ _ hv hw.1, atomKL_mul _ _ hv (sub_pos.mpr hw.2),
    bernCost_atoms _ hw, show 1-(1+m)/2 = (1-m)/2 by ring]
  ring

/-- Exact KL chain rule also when the probability of an output fiber
or of a conditional echo atom vanishes. -/
theorem marginal_cost {p q : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (k : Triple → ℝ) (u a b : ℝ)
    (hpp : marginal leftObs k (true,true) = u*((1+a)/2))
    (hpm : marginal leftObs k (true,false) = u*((1-a)/2))
    (hmp : marginal leftObs k (false,true) = (1-u)*((1+b)/2))
    (hmm : marginal leftObs k (false,false) = (1-u)*((1-b)/2)) :
    localMoment leftObs k (trueStep p q true) 1 = agreeObj p (1-2*q) (u,a,b) := by
  have hp' : 0 < 1-p ∧ 1-p < 1 := ⟨by linarith [hp.2],by linarith [hp.1]⟩
  have hq' : 0 < 1-q ∧ 1-q < 1 := ⟨by linarith [hq.2],by linarith [hq.1]⟩
  have h₁ := fiber_chain u a hp'.1 hq'
  have h₂ := fiber_chain (1-u) b hp.1 hq
  rw [sub_sub_cancel] at h₁
  unfold localMoment
  simp only [pow_one, Fintype.sum_prod_type, Fintype.sum_bool, hpp,hpm,hmp,hmm]
  simp only [trueStep, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, agreeObj, biasCost]
  rw [show (1+(1-2*q))/2 = 1-q by ring, show (1+ -(1-2*q))/2 = q by ring,
    bernCost_atoms u hp', sub_sub_cancel]
  unfold atomKL at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem marginal_midpoint (g : Triple → Obs) (k l : Triple → ℝ) (b : Obs) :
    marginal g (fun a => (k a+l a)/2) b = (marginal g k b + marginal g l b)/2 := by
  unfold marginal
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : g a = b <;> simp [ha]

theorem localMoment_midpoint (g : Triple → Obs) (k l : Triple → ℝ)
    (hk : ∀ a, 0 ≤ k a) (hl : ∀ a, 0 ≤ l a) (P : Obs → ℝ) (hp : ∀ b, 0 < P b) :
    localMoment g (fun a => (k a+l a)/2) P 1 ≤
      (localMoment g k P 1 + localMoment g l P 1)/2 := by
  unfold localMoment
  simp only [pow_one, marginal_midpoint]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun b _ => atomKL_mid ?_ ?_ (hp b)
  · exact Finset.sum_nonneg fun i _ => by split <;> simp [hk]
  · exact Finset.sum_nonneg fun i _ => by split <;> simp [hl]


end
open Lean Elab Command in
run_cmd do
  for result in #[``marginal_cost, ``atomKL_mid, ``localMoment_midpoint] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
