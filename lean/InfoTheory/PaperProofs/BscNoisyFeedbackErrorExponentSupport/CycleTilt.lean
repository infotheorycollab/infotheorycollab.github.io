import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WordOverlap
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.IdentificationEcho
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.KSMoment
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.StateAffinity
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.EchoCost

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m n : ℕ}

def tripleWord (u v w : Word m) := Fin.append u (Fin.append v w)
def flatWord (m : ℕ) (b : Bool) : Word m := fun _ => b
def unaryWord (a : Fin (n+1)) : Word n := fun i => decide (i.val < a.val)

theorem append_distance (x y : Word m) (v w : Word n) :
    wordDistance (Fin.append x v) (Fin.append y w) = wordDistance x y + wordDistance v w := by
  unfold wordDistance
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem triple_distance (u v w x y z : Word m) :
    wordDistance (tripleWord u v w) (tripleWord x y z) =
      wordDistance u x + (wordDistance v y + wordDistance w z) := by
  simp only [tripleWord,append_distance]

theorem distance_symmetric (x y : Word m) : wordDistance x y = wordDistance y x := by
  refine Finset.sum_congr rfl ?_
  intro t _
  cases x t <;> cases y t <;> decide

theorem unary_false (a : Fin (n+1)) : wordDistance (unaryWord a) (flatWord n false) = a.val := by
  by_cases ha : a.val < n
  · let b : Fin n := ⟨a.val,ha⟩
    have h : wordDistance (unaryWord a) (flatWord n false) =
        ∑ t : Fin n, if t < b then (1:ℕ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro t _
      simp [unaryWord,flatWord,b,Fin.lt_def]
      split_ifs <;> omega
    rw [h,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun t : Fin n => t < b) = Finset.Iio b by ext; simp]
    simp [b]
  · have hn : a.val = n := by omega
    have h (t : Fin n) : unaryWord a t = true := by simp [unaryWord,hn,t.isLt]
    simp [wordDistance,h,flatWord,hn]

theorem unary_true (a : Fin (n+1)) : wordDistance (unaryWord a) (flatWord n true) = n-a.val := by
  have h : wordDistance (unaryWord a) (flatWord n false) +
      wordDistance (unaryWord a) (flatWord n true) = n := by
    unfold wordDistance
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl (g:=fun _ => 1) ?_).trans (by simp)
    intro t _
    cases unaryWord a t <;> simp [flatWord]
  rw [unary_false] at h
  omega

def cyclePrefix (m : ℕ) (i : Fin 3) : Word (m+(m+m)) :=
  tripleWord (flatWord m (decide (i=0))) (flatWord m (decide (i=1))) (flatWord m (decide (i=2)))

/-- On the block owned by a message its unary count is adaptive. The other two
messages send opposite constants there. -/
def cycleSuffix (i : Fin 3) (a : Fin (n+1)) : Word (n+(n+n)) :=
  if i = 0 then tripleWord (unaryWord a) (flatWord n true) (flatWord n false)
  else if i = 1 then tripleWord (flatWord n false) (unaryWord a) (flatWord n true)
  else tripleWord (flatWord n true) (flatWord n false) (unaryWord a)

theorem cycle_prefix_distance (m : ℕ) (i : Fin 3) :
    wordDistance (cyclePrefix m i) (cyclePrefix m (i+1)) = 2*m := by
  unfold cyclePrefix
  rw [triple_distance]
  fin_cases i <;> norm_num [wordDistance,flatWord] <;> omega

theorem cycle_suffix_distance (i : Fin 3) (a b : Fin (n+1)) :
    wordDistance (cycleSuffix i a) (cycleSuffix (i+1) b) = n+a.val+(n-b.val) := by
  have h₁ (x : Fin (n+1)) : wordDistance (flatWord n true) (unaryWord x) = n-x.val :=
    (distance_symmetric _ _).trans (unary_true _)
  have h₂ : wordDistance (flatWord n false) (flatWord n true) = n := by
    simp [wordDistance,flatWord]
  fin_cases i <;> norm_num [cycleSuffix,triple_distance,unary_false,h₁,h₂] <;> omega

end
open Lean Elab Command in
run_cmd do
  for result in #[``cycle_prefix_distance,``cycle_suffix_distance,``append_distance,
    ``triple_distance,``distance_symmetric,``unary_false,``unary_true] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def reflectedMean (p q : ℝ) (x y : Bool) :=
  if x = y then bitSign x * ((1-2*p)*(1-2*q)) else 0

def echoDensity (p q : ℝ) (x y z : Word m) :=
  ∑ w, midpointKernel p x y w * wordKernel q w z

theorem echoDensity_nonneg {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (x y z : Word m) : 0 ≤ echoDensity p q x y z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (midpoint_nonneg hp _ _ _) (word_nonneg hq _ _)

theorem echoDensity_mass (p q : ℝ) (x y : Word m) : ∑ z, echoDensity p q x y z = 1 := by
  unfold echoDensity
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,word_mass,mul_one,midpoint_mass]

theorem stateProbability_echo (p q : ℝ) (x y : Word m) (g : Word m → S) (s : S) :
    stateProbability p q x y g s = ∑ z, if g z = s then echoDensity p q x y z else 0 := by
  unfold stateProbability stateLaw echoDensity
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : g z = s <;> simp [h]

theorem stateProbability_le {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (x y : Word m) (g : Word m → S) (s : S) : stateProbability p q x y g s ≤ 1 := by
  rw [stateProbability_echo]
  refine (Finset.sum_le_sum ?_).trans_eq (echoDensity_mass p q x y)
  intro z _
  split
  · exact le_rfl
  · exact echoDensity_nonneg hp hq _ _ _

theorem echo_moment (p q : ℝ) (x y : Word m) (b : Fin m → ℝ) :
    ∑ z, echoDensity p q x y z * exp (∑ t, b t * bitSign (z t)) =
      ∏ t, signMoment (reflectedMean p q (x t) (y t)) (b t) := by
  let F := fun t (v : Bool) =>
    idBit (idPlus p q) (xor (y t) (x t)) (!(xor v (x t))) * exp (b t * bitSign v)
  have he (z : Word m) : echoDensity p q x y z * exp (∑ t, b t * bitSign (z t)) =
      ∏ t, F t (z t) := by
    rw [echoDensity,echo_marginal,exp_sum,idKernel,← Finset.prod_mul_distrib]
    rfl
  simp_rw [he]
  rw [word_product_sum]
  refine Finset.prod_congr rfl ?_
  intro t _
  cases hx : x t <;> cases hy : y t <;>
    simp [F,hx,hy,reflectedMean,bitSign,idBit,idPlus,signMoment] <;> ring

theorem state_chernoff {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (x y : Word m) (g : Word m → S) (s : S) (b : Fin m → ℝ) (v : ℝ)
    (h : ∀ z, g z = s → v ≤ ∑ t, b t * bitSign (z t)) :
    stateProbability p q x y g s * exp v ≤
      ∏ t, signMoment (reflectedMean p q (x t) (y t)) (b t) := by
  rw [stateProbability_echo,Finset.sum_mul,← echo_moment]
  apply Finset.sum_le_sum
  intro z _
  split
  · rename_i hz
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h _ hz)) (echoDensity_nonneg hp hq _ _ _)
  · rw [zero_mul]
    exact mul_nonneg (echoDensity_nonneg hp hq _ _ _) (exp_pos _).le

end
open Lean Elab Command in
run_cmd do
  for result in #[``stateProbability_le,``state_chernoff,``echoDensity_nonneg,
    ``echoDensity_mass,``stateProbability_echo,``echo_moment] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

def cycleWeight (m : ℕ) (i : Fin 3) : Fin (m+(m+m)) → ℝ :=
  let L := fun j : Fin 3 => if i = j then (0:ℝ) else if i+1 = j then 1 else -1
  Fin.append (fun _ : Fin m => L 0) (Fin.append (fun _ : Fin m => L 1) (fun _ : Fin m => L 2))

def cycleTilt (u : ℝ) := u / (1+ksProxy u)

theorem cycle_signal {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2) :
    0 < (1-2*p)*(1-2*q) ∧ (1-2*p)*(1-2*q) < 1 := by
  constructor
  · exact mul_pos (by linarith [hp.2]) (by linarith [hq.2])
  · exact (mul_le_of_le_one_right (by linarith [hp.2] : 0 ≤ 1-2*p)
      (by linarith [hq.1] : 1-2*q ≤ 1)).trans_lt (by linarith [hp.1])

theorem cycle_moment_bound {u : ℝ} (hu : 0 < u ∧ u < 1) (m : ℕ) :
    signMoment 0 (-cycleTilt u)^m * signMoment (-u) (cycleTilt u)^m ≤
      exp (-2*m*ksGain u) := by
  have h₁ := signMoment_zero (-cycleTilt u)
  have h₂ := ks_moment_signed (u:=-u) (by rw [abs_neg,abs_of_pos hu.1]; exact hu.2) (cycleTilt u)
  rw [abs_neg,abs_of_pos hu.1] at h₂
  have h₃ : 0 ≤ signMoment (-u) (cycleTilt u) := by
    unfold signMoment
    have h : 0 < 1 + -u := by linarith [hu.2]
    have h' : 0 < 1 - -u := by linarith [hu.1]
    positivity
  rw [← mul_pow]
  have h₄ : 0 ≤ signMoment 0 (-cycleTilt u) := by unfold signMoment; norm_num; positivity
  refine (pow_le_pow_left₀ (mul_nonneg h₄ h₃)
    (mul_le_mul h₁ h₂ h₃ (exp_pos _).le) m).trans_eq ?_
  rw [← exp_add,← exp_nat_mul]
  congr 1
  have hv : 0 < 1+ksProxy u := by linarith [(proxy_bounds hu).1]
  unfold cycleTilt ksGain
  field_simp
  ring

theorem cycle_products (p q t : ℝ) (m : ℕ) (i : Fin 3) :
    let x := cyclePrefix m i
    let y := cyclePrefix m (i+1)
    let u := (1-2*p)*(1-2*q)
    (∏ j, signMoment (reflectedMean p q (x j) (y j)) (-t * cycleWeight m i j)) =
        signMoment 0 (-t)^m * signMoment (-u) t^m ∧
    (∏ j, signMoment (reflectedMean p q (x j) (y j)) (t * cycleWeight m (i+1) j)) =
        signMoment 0 (-t)^m * signMoment (-u) t^m := by
  have h₀ (a : ℝ) : signMoment a 0 = 1 := by simp [signMoment]; ring
  have hs : signMoment 0 t = signMoment 0 (-t) := by rw [signMoment,signMoment,neg_neg]; ring
  dsimp only
  fin_cases i <;> constructor <;>
    simp only [Fin.prod_univ_add,cyclePrefix,tripleWord,cycleWeight,Fin.append_left,Fin.append_right] <;>
    norm_num [flatWord,reflectedMean,bitSign,h₀,hs] <;> ring

end
open Lean Elab Command in
run_cmd do
  for result in #[``cycle_signal,``cycle_moment_bound,``cycle_products] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
