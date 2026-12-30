import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RivalRounding
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PrefixSelection
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.StateAffinity
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RandomTilt
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExpurgateRows
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.AchievableLimit

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {M K m : ℕ} {τ : ℝ}

def rivalCore (B A τ : ℝ) := B/2 + A*angularFactor/2 + (1-2*τ)*A
def rivalPenalty (B τ : ℝ) := 3*B/2 + rivalSlack (normBudget τ)

theorem flat_distance {x : Fin M → Word m} {ε : ℝ} (hx : FlatPrefix x ε)
    {i j : Fin M} (hij : i ≠ j) :
    ((m:ℝ)-ε)/2 ≤ (wordDistance (x i) (x j):ℝ) := by
  have he (t) : signRow x i t*signRow x j t =
      1-2*((if x i t = x j t then 0 else 1 : ℕ):ℝ) := by
    unfold signRow
    cases x i t <;> cases x j t <;> norm_num [bitSign]
  have h := (abs_le.mp (hx.pair i j hij)).2
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  rw [wordDistance,Nat.cast_sum]
  linarith

theorem state_symmetric {S : Type} [Fintype S] [DecidableEq S] (p q : ℝ)
    (x y : Word m) (g : Word m → S) (s : S) :
    stateProbability p q x y g s = stateProbability p q y x g s := by
  have he (z : Word m) : midpointKernel p x y z = midpointKernel p y x z := by
    apply Finset.prod_congr rfl
    intro t _
    by_cases h : x t = y t
    · simp [h]
    · simp [h,Ne.symm h]
  simp only [stateProbability,he]

theorem state_root_exp {P E : ℝ} (h : P ≤ exp E) : sqrt P ≤ exp (E/2) := by
  refine sqrt_le_iff.mpr ⟨(exp_pos _).le,h.trans_eq ?_⟩
  rw [sq,← exp_add,add_halves]

theorem rival_term {m l B A τ ε X Y D F θ : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hm : 0 ≤ m)
    (hs : m*A*angularFactor ≤ l*B) (ht : 0 ≤ θ)
    (hx : (m-ε)/2 ≤ X) (hy : l*θ-ε ≤ Y)
    (hd : 1-2*τ ≤ angularFactor*(θ-1/2)+(D+F)/2) :
    -X*B + (((-m*A*D + ε*rivalSlack (normBudget τ))/2 +
      (-m*A*F + ε*rivalSlack (normBudget τ))/2) + -Y*B) ≤
    -m*rivalCore B A τ + ε*rivalPenalty B τ := by
  unfold rivalCore rivalPenalty
  linarith only [mul_le_mul_of_nonneg_right hs ht,mul_le_mul_of_nonneg_right hx hB,
    mul_le_mul_of_nonneg_right hy hB,mul_le_mul_of_nonneg_left hd (mul_nonneg hm hA)]

theorem rival_exp_term {m l B A τ ε X Y D F θ P Q : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hm : 0 ≤ m)
    (hs : m*A*angularFactor ≤ l*B) (ht : 0 ≤ θ)
    (hx : (m-ε)/2 ≤ X) (hy : l*θ-ε ≤ Y)
    (hd : 1-2*τ ≤ angularFactor*(θ-1/2)+(D+F)/2)
    (hP : P ≤ exp (-m*A*D + ε*rivalSlack (normBudget τ)))
    (hQ : Q ≤ exp (-m*A*F + ε*rivalSlack (normBudget τ))) :
    exp (-X*B) * (sqrt P * sqrt Q * exp (-Y*B)) ≤
      exp (-m*rivalCore B A τ + ε*rivalPenalty B τ) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul (state_root_exp hP) (state_root_exp hQ) (sqrt_nonneg _) (exp_pos _).le)
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  exact rival_term hB hA hm hs ht hx hy hd

end
open Lean Elab Command in
run_cmd do
  for result in #[``flat_distance,``state_symmetric,``rival_exp_term,``state_root_exp,
    ``rival_term] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {m l M K : ℕ} {τ : ℝ}

def rivalErrorBound (M K m : ℕ) (B A τ ε : ℝ) :=
  (Fintype.card (RivalState M K τ):ℝ)^2 *
    exp (-(m:ℝ)*rivalCore B A τ + ε*rivalPenalty B τ)

theorem rival_affinity {p q ε : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2)
    (ht : RivalGrid K τ) {x : Fin M → Word m} (hx : FlatPrefix x ε) (hm : 0 < m)
    (c : Fin M → RivalState M K τ → Word l)
    (hc : ∀ i j, i ≠ j → ∀ s t, l*suffixAngle i j s t - ε ≤ (wordDistance (c i s) (c j t):ℝ))
    (hs : m*ksGain ((1-2*p)*(1-2*q))*angularFactor ≤ l*bscB p)
    {i j : Fin M} (hij : i ≠ j) :
    let u := (1-2*p)*(1-2*q)
    affinity p q (stateEncoder x (rivalRule ht x u) c) i j ≤
      rivalErrorBound M K m (bscB p) (ksGain u) τ ε := by
  intro u
  have hB := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
  have hA : 0 ≤ ksGain u := le_trans (by positivity) (ks_gain_bounds (rival_signal hp hq)).1
  refine (state_affinity ⟨hp.1,by linarith [hp.2]⟩ ⟨hq.1,by linarith [hq.2]⟩ _ _ _ _ _).trans ?_
  have he : rivalErrorBound M K m (bscB p) (ksGain u) τ ε =
      ∑ _s : RivalState M K τ, ∑ _t : RivalState M K τ,
        exp (-(m:ℝ)*rivalCore (bscB p) (ksGain u) τ + ε*rivalPenalty (bscB p) τ) := by
    simp [rivalErrorBound,sq,mul_assoc]
  rw [he]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  rw [state_symmetric p q (x i) (x j) (rivalRule ht x u j) t]
  have hθ : 0 ≤ suffixAngle i j s t := div_nonneg (arccos_nonneg _) pi_pos.le
  exact rival_exp_term hB.le hA (Nat.cast_nonneg _) hs hθ (flat_distance hx hij)
    (hc i j hij s t) (suffix_gain ht hij s t) (rival_probability hp hq ht hx hm hij s)
      (rival_probability hp hq ht hx hm hij.symm t)

theorem rival_code {p q ε : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2)
    (ht : RivalGrid K τ) {x : Fin M → Word m} (hx : FlatPrefix x ε) (hm : 0 < m)
    (hM : 0 < M) (c : Fin M → RivalState M K τ → Word l)
    (hc : ∀ i j, i ≠ j → ∀ s t, l*suffixAngle i j s t - ε ≤ (wordDistance (c i s) (c j t):ℝ))
    (hs : m*ksGain ((1-2*p)*(1-2*q))*angularFactor ≤ l*bscB p) :
    maximalCode p q (m+l) M
      (M*rivalErrorBound M K m (bscB p) (ksGain ((1-2*p)*(1-2*q))) τ ε) := by
  let u := (1-2*p)*(1-2*q)
  let E := stateEncoder x (rivalRule ht x u) c
  let D := rivalErrorBound M K m (bscB p) (ksGain u) τ ε
  obtain ⟨dec,hd⟩ := ml_affinity p q hM E
  refine ⟨E,dec,fun i => (hd i).trans ?_⟩
  change _ ≤ (M:ℝ)*D
  rw [show (M:ℝ)*D = ∑ _j : Fin M, D by simp]
  apply Finset.sum_le_sum
  intro j _
  split
  · unfold D rivalErrorBound
    positivity
  · rename_i hij
    exact rival_affinity hp hq ht hx hm c hc hs (Ne.symm hij)

end
open Lean Elab Command in
run_cmd do
  for result in #[``rival_affinity,``rival_code] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {M K : ℕ} {τ : ℝ}

def rivalComplexity (τ : ℝ) := 4 + 6*((rivalBudget τ:ℝ)+1)

theorem rival_complexity_lower (τ : ℝ) : 10 ≤ rivalComplexity τ := by
  unfold rivalComplexity
  linarith [Nat.cast_nonneg (α:=ℝ) (rivalBudget τ)]

theorem rival_count (K : ℕ) (τ : ℝ) {X : ℝ} (hX : 0 ≤ X) (hK : (K:ℝ)+2 ≤ exp X)
    (hM : 1 ≤ M) (hM' : (M:ℝ) ≤ 2*exp X) :
    let L := rivalComplexity τ*X
    (4:ℝ)*(M:ℝ)^4 ≤ exp L ∧
      (Fintype.card (RivalTest M K τ):ℝ) ≤ exp L ∧
      (M:ℝ)*(Fintype.card (RivalState M K τ):ℝ)^2 ≤ exp L := by
  intro L
  have ht : 2 ≤ exp X := by linarith [Nat.cast_nonneg (α:=ℝ) K]
  have h₁ : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have ha : (M:ℝ) ≤ exp (2*X) := by
    rw [two_mul,exp_add]
    exact hM'.trans (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
  have hb : (M:ℝ)*(K+1)+1 ≤ exp (3*X) := by
    rw [show 3*X = 2*X+X by ring,exp_add]
    refine le_trans ?_ (mul_le_mul ha hK (by positivity) (exp_pos _).le)
    linarith
  let N := (Fintype.card (RivalState M K τ):ℝ)
  have hc : N ≤ exp (((rivalBudget τ:ℝ)+1)*(3*X)) := by
    have hc' := Nat.cast_le (α:=ℝ) |>.mpr (sparse_card M K (rivalBudget τ))
    push_cast at hc'
    refine hc'.trans ?_
    rw [← Nat.cast_succ (rivalBudget τ),exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hb _
  have he : ((M:ℝ)*N)^2 ≤ exp L := by
    refine (pow_le_pow_left₀ (by unfold N; positivity)
      (mul_le_mul ha hc (by unfold N; positivity) (exp_pos _).le) 2).trans_eq ?_
    rw [← exp_add,sq,← exp_add]
    unfold L rivalComplexity
    congr 1
    ring
  refine ⟨?_,?_,?_⟩
  · have h₂ : 4 ≤ exp (2*X) := by rw [two_mul,exp_add]; nlinarith
    refine (mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) ha 4)
      (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast
    unfold L
    linarith [mul_le_mul_of_nonneg_right (rival_complexity_lower τ) hX]
  · have hd : Fintype.card (RivalTest M K τ) ≤ Fintype.card (RivalIndex M K τ × RivalIndex M K τ) :=
      Fintype.card_subtype_le _
    refine (Nat.cast_le.mpr hd).trans ?_
    simpa only [RivalIndex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq,N] using he
  · rw [mul_pow] at he
    exact le_trans (mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ (M:ℝ)^2 by nlinarith)
      (sq_nonneg N)) he

end
open Lean Elab Command in
run_cmd do
  for result in #[``rival_complexity_lower,``rival_count] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
