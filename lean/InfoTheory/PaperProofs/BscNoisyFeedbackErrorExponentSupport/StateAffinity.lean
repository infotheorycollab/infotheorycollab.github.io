import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.OneBitSuffix
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.MLAffinity

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport Real
noncomputable section
variable {K m l : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def stateEncoder (x : Fin K → Word m) (g : Fin K → Word m → S)
    (c : Fin K → S → Word l) : FeedbackEncoder K (m+l) :=
  fun t i z => if ht : t.val < m then x i ⟨t.val,ht⟩
    else c i (g i (fun a => z ⟨a.val,lt_of_lt_of_le a.isLt (le_of_not_gt ht)⟩)) ⟨t.val-m,by omega⟩

theorem state_initial (x : Fin K → Word m) (g : Fin K → Word m → S)
    (c : Fin K → S → Word l) (i : Fin K) (z : Word m) (w : Word l) (t : Fin m) :
    stateEncoder x g c (t.castAdd l) i (prefixOf (Fin.append z w) (t.castAdd l)) = x i t := by
  simp [stateEncoder,t.isLt]

theorem state_final (x : Fin K → Word m) (g : Fin K → Word m → S)
    (c : Fin K → S → Word l) (i : Fin K) (z : Word m) (w : Word l) (t : Fin l) :
    stateEncoder x g c (t.natAdd m) i (prefixOf (Fin.append z w) (t.natAdd m)) =
      c i (g i z) t := by
  unfold stateEncoder
  rw [dite_eq_right (by simp)]
  congr 1
  · apply congrArg (g i)
    funext a
    exact Fin.append_left z w a
  · exact Fin.ext (by simp)

def stateLaw (q : ℝ) (g : Word m → S) (y : Word m) (s : S) :=
  ∑ z, if g z = s then wordKernel q y z else 0

def stateProbability (p q : ℝ) (x y : Word m) (g : Word m → S) (s : S) :=
  ∑ w, midpointKernel p x y w * stateLaw q g w s

def stateMixture (p q : ℝ) (g : Word m → S) (c : S → Word l) (y : Word m) (v : Word l) :=
  ∑ s, stateLaw q g y s * wordKernel p (c s) v

theorem stateLaw_nonneg {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (g : Word m → S) (y : Word m)
    (s : S) : 0 ≤ stateLaw q g y s :=
  Finset.sum_nonneg fun _ _ => by split; exact word_nonneg hq _ _; exact le_rfl

theorem mixture_output (p q : ℝ) (x : Fin K → Word m) (g : Fin K → Word m → S)
    (c : Fin K → S → Word l) (i : Fin K) (y : Word m) (v : Word l) :
    noisyOutputProb p q (stateEncoder x g c) i (Fin.append y v) =
      wordKernel p (x i) y * stateMixture p q (g i) (c i) y v := by
  have h : stateMixture p q (g i) (c i) y v =
      ∑ z, wordKernel q y z * wordKernel p (c i (g i z)) v := by
    unfold stateMixture stateLaw
    simp only [Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  rw [h]
  unfold noisyOutputProb
  rw [append_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro z _
  simp only [Fin.prod_univ_add,state_initial,state_final,Fin.append_left,Fin.append_right,
    Finset.prod_mul_distrib]
  simp only [← Finset.mul_sum,echo_kernel_sum,mul_one]
  unfold wordKernel
  ring

end
open Lean Elab Command in
run_cmd do
  for result in #[``mixture_output,``stateLaw_nonneg,``state_initial,``state_final] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m l : ℕ} {S : Type} [Fintype S] [DecidableEq S]

theorem sqrt_sum_bound (f : S → ℝ) (hf : ∀ s, 0 ≤ f s) :
    sqrt (∑ s, f s) ≤ ∑ s, sqrt (f s) := by
  refine sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => sqrt_nonneg _,?_⟩
  rw [sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  exact (mul_self_sqrt (hf s)).symm.le.trans
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f:=fun s => sqrt (f s)) (fun i _ => sqrt_nonneg _) (Finset.mem_univ s)) (sqrt_nonneg _))

theorem word_affinity {p : ℝ} (hp : 0 < p ∧ p < 1) (x y : Word l) :
    ∑ v, sqrt (wordKernel p x v * wordKernel p y v) =
      exp (-(wordDistance x y:ℝ)*bscB p) := by
  simp_rw [word_overlap hp]
  rw [← Finset.mul_sum,midpoint_mass,mul_one]

theorem mixture_bound {p q : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (g h : Word m → S) (c d : S → Word l) (y : Word m) :
    ∑ v, sqrt (stateMixture p q g c y v * stateMixture p q h d y v) ≤
      ∑ s, ∑ t, sqrt (stateLaw q g y s * stateLaw q h y t) *
       exp (-(wordDistance (c s) (d t):ℝ)*bscB p) := by
  let A := fun v s => stateLaw q g y s * wordKernel p (c s) v
  let B := fun v t => stateLaw q h y t * wordKernel p (d t) v
  have hA (v s) : 0 ≤ A v s := mul_nonneg (stateLaw_nonneg hq _ _ _)
    (word_nonneg ⟨hp.1.le,hp.2.le⟩ _ _)
  have hB (v t) : 0 ≤ B v t := mul_nonneg (stateLaw_nonneg hq _ _ _)
    (word_nonneg ⟨hp.1.le,hp.2.le⟩ _ _)
  have he (v) : sqrt (stateMixture p q g c y v * stateMixture p q h d y v) ≤
      ∑ s, ∑ t, sqrt (stateLaw q g y s * stateLaw q h y t) *
       sqrt (wordKernel p (c s) v * wordKernel p (d t) v) := by
    change sqrt ((∑ s, A v s)*(∑ t, B v t)) ≤ _
    rw [sqrt_mul (Finset.sum_nonneg fun s _ => hA v s)]
    refine (mul_le_mul (sqrt_sum_bound _ (hA v)) (sqrt_sum_bound _ (hB v))
      (sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => sqrt_nonneg _)).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← sqrt_mul (hA v s)]
    unfold A B
    rw [mul_mul_mul_comm,sqrt_mul (mul_nonneg (stateLaw_nonneg hq _ _ _) (stateLaw_nonneg hq _ _ _))]
  refine (Finset.sum_le_sum fun v _ => he v).trans_eq ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum,word_affinity hp]

end
open Lean Elab Command in
run_cmd do
  for result in #[``mixture_bound,``sqrt_sum_bound,``word_affinity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m l K : ℕ} {S : Type} [Fintype S] [DecidableEq S]

theorem state_cauchy {p q : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (x y : Word m) (g h : Word m → S) (s t : S) :
    (∑ w, midpointKernel p x y w * sqrt (stateLaw q g w s * stateLaw q h w t)) ≤
      sqrt (stateProbability p q x y g s) * sqrt (stateProbability p q x y h t) := by
  have hw (w) := midpoint_nonneg ⟨hp.1.le,hp.2.le⟩ x y w
  have H := Real.sum_sqrt_mul_sqrt_le Finset.univ
    (fun w => mul_nonneg (hw w) (stateLaw_nonneg hq g w s))
    (fun w => mul_nonneg (hw w) (stateLaw_nonneg hq h w t))
  refine le_trans (le_of_eq ?_) H
  apply Finset.sum_congr rfl
  intro w _
  rw [← sqrt_mul (mul_nonneg (hw w) (stateLaw_nonneg hq g w s)),mul_mul_mul_comm,
    sqrt_mul (mul_nonneg (hw w) (hw w)),sqrt_mul_self (hw w)]

theorem state_affinity {p q : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (x : Fin K → Word m) (g : Fin K → Word m → S) (c : Fin K → S → Word l)
    (i j : Fin K) :
    affinity p q (stateEncoder x g c) i j ≤ exp (-(wordDistance (x i) (x j):ℝ)*bscB p) *
      ∑ s, ∑ t, sqrt (stateProbability p q (x i) (x j) (g i) s) *
        sqrt (stateProbability p q (x i) (x j) (g j) t) *
        exp (-(wordDistance (c i s) (c j t):ℝ)*bscB p) := by
  let D := exp (-(wordDistance (x i) (x j):ℝ)*bscB p)
  let w := midpointKernel p (x i) (x j)
  let A := fun y s t => sqrt (stateLaw q (g i) y s * stateLaw q (g j) y t)
  let B := fun s t => exp (-(wordDistance (c i s) (c j t):ℝ)*bscB p)
  have hd : 0 ≤ D := (exp_pos _).le
  have hw : ∀ y, 0 ≤ w y := midpoint_nonneg ⟨hp.1.le,hp.2.le⟩ _ _
  have h (y : Word m) : (∑ v : Word l,
      sqrt (noisyOutputProb p q (stateEncoder x g c) i (Fin.append y v) *
        noisyOutputProb p q (stateEncoder x g c) j (Fin.append y v))) ≤
      D * (w y * ∑ s, ∑ t, A y s t*B s t) := by
    rw [← mul_assoc D]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mixture_bound hp hq (g i) (g j) (c i) (c j) y) (mul_nonneg hd (hw y)))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have hx := word_nonneg (m:=m) ⟨hp.1.le,hp.2.le⟩
    rw [mixture_output,mixture_output,mul_mul_mul_comm,
      sqrt_mul (mul_nonneg (hx (x i) y) (hx (x j) y)),word_overlap hp]
  unfold affinity
  rw [append_sum]
  refine (Finset.sum_le_sum fun y _ => h y).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hd
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro t _
  simp only [← mul_assoc,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (state_cauchy hp hq (x i) (x j) (g i) (g j) s t) (exp_pos _).le

end
open Lean Elab Command in
run_cmd do
  for result in #[``state_affinity,``state_cauchy] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
