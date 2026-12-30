import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RenyiFactor
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.EchoCost
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.EchoIgnoring

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
noncomputable section

variable {m n : ℕ}

def simError (p q : ℝ) (enc : FeedbackEncoder m n) (dec : Decoder m n) (i : Fin m) :=
  ∑ x, if dec (Prod.fst ∘ x) ≠ i then path (simLaw p q enc i) x else 0

def seedError (p : ℝ) (enc : FeedbackEncoder m n) (dec : Decoder m n)
    (i : Fin m) (z : Fin n → Bool) :=
  ∑ y, if dec y ≠ i then bscProb p (seedEncoder enc z) i y else 0

theorem sim_mixture (p q : ℝ) (enc : FeedbackEncoder m n) (dec : Decoder m n) (i : Fin m) :
    simError p q enc dec i =
      ∑ z, path (echoStep (rad ((1-2*p)*(1-2*q))) enc i) z * seedError p enc dec i z := by
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Obs) :=
    { toFun := fun yz t => (yz.1 t, yz.2 t)
      invFun := fun x => (Prod.fst ∘ x, Prod.snd ∘ x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold simError
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold seedError
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (if dec y ≠ i then path (simLaw p q enc i) (e (y,z)) else 0) = _
  rw [mul_ite,mul_zero]
  split
  · unfold path simLaw simulatedStep
    rw [Finset.prod_mul_distrib,mul_comm]
    rfl
  · rfl

theorem sim_error_min {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (hm : 0 < m) (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    noisyMinError p (1/2) n m ≤ (1/(m:ℝ)) * ∑ i, simError p q enc dec i := by
  classical
  have hs (i : Fin m) : ∃ z, seedError p enc dec i z ≤ simError p q enc dec i := by
    obtain ⟨w,_,hw⟩ := Finset.exists_min_image Finset.univ (seedError p enc dec i)
      Finset.univ_nonempty
    refine ⟨w,?_⟩
    rw [sim_mixture]
    let g := rad ((1-2*p)*(1-2*q))
    have h : ∑ z, path (echoStep g enc i) z = 1 := path_mass _ (fun _ _ => rad_sum _ _)
    calc
      _ = ∑ z, path (echoStep g enc i) z * seedError p enc dec i w := by
        rw [← Finset.sum_mul,h,one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hw z hz) ?_
        exact Finset.prod_nonneg fun t _ =>
          rad_nonneg ⟨(simulated_bias hp hq).1,(simulated_bias hp hq).2.le⟩ _ _
  choose z hz using hs
  let enc' : FeedbackEncoder m n := fun t i _ => enc t i (prefixOf (z i) t)
  have hp' : p ≤ 1 := by linarith [hp.2]
  rw [noisyMinError_half hm hp.1.le hp']
  let f := fun a : FeedbackEncoder m n × (Fin n → Bool) × Decoder m n =>
    avgErrorProb p (seedEncoder a.1 a.2.1) a.2.2
  have he : nonfeedbackMinError p n m ≤ avgErrorProb p (seedEncoder enc' (fun _ => false)) dec := by
    unfold nonfeedbackMinError
    refine csInf_le ?_ ⟨enc',fun _ => false,dec,rfl⟩
    apply (Set.finite_range f).bddBelow.mono
    rintro _ ⟨a,b,c,rfl⟩
    exact ⟨(a,b,c),rfl⟩
  exact he.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hz i) (by positivity))
end

open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``sim_error_min
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "sim_error_min depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
