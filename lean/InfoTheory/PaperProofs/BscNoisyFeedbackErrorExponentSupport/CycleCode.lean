import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CycleTilt
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.StateAffinity
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExpurgateRows
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RandomTilt

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {m n : ℕ}

def clippedCount (n : ℕ) (a : ℝ) : Fin (n+1) :=
  ⟨min n ⌊a⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem clipped_upper {a : ℝ} {s : Fin (n+1)} (h : clippedCount n a = s)
    (hs : s.val < n) : a ≤ s.val + (1:ℝ) := by
  subst s
  change min n ⌊a⌋₊ < n at hs
  change a ≤ (min n ⌊a⌋₊ : ℕ) + (1:ℝ)
  rw [min_eq_right (show ⌊a⌋₊ ≤ n by omega)]
  exact (Nat.lt_floor_add_one _).le

theorem clipped_lower {a : ℝ} {s : Fin (n+1)} (h : clippedCount n a = s)
    (hs : 0 < s.val) : (s.val:ℝ) ≤ a := by
  subst s
  change 0 < min n ⌊a⌋₊ at hs
  have ha : 0 ≤ a := by
    by_contra! hn
    rw [Nat.floor_of_nonpos hn.le] at hs
    omega
  exact le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le ha)

def tiltScore (b : Fin m → ℝ) (z : Word m) := ∑ t, b t * bitSign (z t)

def cycleState (m n : ℕ) (B u : ℝ) (i : Fin 3) (z : Word (m+(m+m))) :=
  clippedCount n ((n:ℝ)/2 + tiltScore (fun j => cycleTilt u * cycleWeight m i j) z / (2*B))

theorem root_state {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (x y : Word m) (g : Word m → Fin (n+1)) (s : Fin (n+1)) (b : Fin m → ℝ)
    (D V : ℝ)
    (hm : (∏ t, signMoment (reflectedMean p q (x t) (y t)) (b t)) ≤ exp (-2*D))
    (hv : 0 ≤ V ∨ ∀ z, g z = s → -2*(V+D) ≤ tiltScore b z) :
    sqrt (stateProbability p q x y g s) ≤ exp V := by
  refine sqrt_le_iff.mpr ⟨(exp_pos _).le,?_⟩
  rw [sq,← exp_add]
  rcases hv with hv|hv
  · exact (stateProbability_le hp hq x y g s).trans (one_le_exp (by linarith))
  · have h := (state_chernoff hp hq x y g s b _ hv).trans hm
    apply (mul_le_mul_iff_left₀ (exp_pos (-2*(V+D)))).mp
    rw [← exp_add,show V+V+ -2*(V+D) = -2*D by ring]
    exact h

theorem cycle_left {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    {B : ℝ} (hB : 0 < B) (i : Fin 3) (s : Fin (n+1))
    (hsplit : m*ksGain ((1-2*p)*(1-2*q)) ≤ n*B/2) :
    let u := (1-2*p)*(1-2*q)
    sqrt (stateProbability p q (cyclePrefix m i) (cyclePrefix m (i+1))
      (cycleState m n B u i) s) ≤ exp (-(m:ℝ)*ksGain u + B + B*((s.val:ℝ)-(n:ℝ)/2)) := by
  intro u
  apply root_state ⟨hp.1.le,by linarith [hp.2]⟩ ⟨hq.1.le,by linarith [hq.2]⟩
    _ _ _ _ (fun j => -cycleTilt u * cycleWeight m i j) (m*ksGain u)
  · rw [(cycle_products p q (cycleTilt u) m i).1]
    convert cycle_moment_bound (cycle_signal hp hq) m using 2
    ring
  · by_cases hs : s.val < n
    · right
      intro z hz
      have h := clipped_upper hz hs
      have he : tiltScore (fun j => -cycleTilt u * cycleWeight m i j) z =
          -tiltScore (fun j => cycleTilt u * cycleWeight m i j) z := by
        simp [tiltScore,neg_mul,Finset.sum_neg_distrib]
      rw [he]
      have hl := (div_le_iff₀ (show 0 < 2*B by positivity)).mp (le_sub_iff_add_le'.mpr h)
      linarith
    · left
      rw [show s.val = n by omega]
      change (m:ℝ)*ksGain u ≤ n*B/2 at hsplit
      linarith

theorem cycle_right {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    {B : ℝ} (hB : 0 < B) (i : Fin 3) (s : Fin (n+1))
    (hsplit : m*ksGain ((1-2*p)*(1-2*q)) ≤ n*B/2) :
    let u := (1-2*p)*(1-2*q)
    sqrt (stateProbability p q (cyclePrefix m i) (cyclePrefix m (i+1))
      (cycleState m n B u (i+1)) s) ≤ exp (-(m:ℝ)*ksGain u + B + B*((n:ℝ)/2-s.val)) := by
  intro u
  apply root_state ⟨hp.1.le,by linarith [hp.2]⟩ ⟨hq.1.le,by linarith [hq.2]⟩
    _ _ _ _ (fun j => cycleTilt u * cycleWeight m (i+1) j) (m*ksGain u)
  · rw [(cycle_products p q (cycleTilt u) m i).2]
    convert cycle_moment_bound (cycle_signal hp hq) m using 2
    ring
  · by_cases hs : 0 < s.val
    · right
      intro z hz
      have h := clipped_lower hz hs
      have hl := (le_div_iff₀ (show 0 < 2*B by positivity)).mp (sub_le_iff_le_add'.mpr h)
      linarith
    · left
      rw [show s.val = 0 by omega,Nat.cast_zero]
      change (m:ℝ)*ksGain u ≤ n*B/2 at hsplit
      linarith

end
open Lean Elab Command in
run_cmd do
  for result in #[``cycle_left,``cycle_right,``clipped_upper,``clipped_lower,``root_state] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {m n : ℕ}

def cyclePadded (n r : ℕ) (i : Fin 3) (a : Fin (n+1)) :=
  Fin.append (cycleSuffix i a) (flatWord r true)

theorem cycle_padded_distance (r : ℕ) (i : Fin 3) (s t : Fin (n+1)) :
    (wordDistance (cyclePadded n r i s) (cyclePadded n r (i+1) t):ℝ) =
      2*(n:ℝ) + s.val - t.val := by
  have ht : t.val ≤ n := by omega
  have hr : wordDistance (flatWord r true) (flatWord r true) = 0 := by simp [wordDistance]
  rw [cyclePadded,cyclePadded,append_distance,cycle_suffix_distance,hr,add_zero,
    Nat.cast_add,Nat.cast_add,Nat.cast_sub ht]
  ring

def cycleError (B A : ℝ) (m n : ℕ) :=
  ((n:ℝ)+1)^2 * exp (2*B-2*m*A-2*(m+n:ℝ)*B)

theorem cycle_affinity {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (r : ℕ) (i : Fin 3) (hsplit : m*ksGain ((1-2*p)*(1-2*q)) ≤ n*bscB p/2) :
    let u := (1-2*p)*(1-2*q)
    affinity p q (stateEncoder (cyclePrefix m) (cycleState m n (bscB p) u) (cyclePadded n r))
      i (i+1) ≤ cycleError (bscB p) (ksGain u) m n := by
  intro u
  have hB := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
  refine (state_affinity ⟨hp.1,by linarith [hp.2]⟩ ⟨hq.1.le,by linarith [hq.2]⟩ _ _ _ _ _).trans ?_
  rw [cycle_prefix_distance]
  let C := exp (2*bscB p-2*m*ksGain u-2*(m+n:ℝ)*bscB p)
  have he : cycleError (bscB p) (ksGain u) m n = ∑ _s : Fin (n+1), ∑ _t : Fin (n+1), C := by
    simp [cycleError,C,sq,mul_assoc]
  rw [he]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  rw [cycle_padded_distance]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul (cycle_left hp hq hB i s hsplit) (cycle_right hp hq hB i t hsplit)
      (sqrt_nonneg _) (exp_pos _).le) (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  unfold C
  rw [← exp_add,← exp_add,← exp_add]
  push_cast
  congr 1
  ring

theorem cycle_code {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (r : ℕ) (hsplit : m*ksGain ((1-2*p)*(1-2*q)) ≤ n*bscB p/2) :
    maximalCode p q ((m+(m+m))+((n+(n+n))+r)) 3
      (3*cycleError (bscB p) (ksGain ((1-2*p)*(1-2*q))) m n) := by
  let u := (1-2*p)*(1-2*q)
  let E := stateEncoder (cyclePrefix m) (cycleState m n (bscB p) u) (cyclePadded n r)
  let D := cycleError (bscB p) (ksGain u) m n
  obtain ⟨dec,hd⟩ := ml_affinity p q (by decide) E
  refine ⟨E,dec,fun i => (hd i).trans ?_⟩
  change _ ≤ 3*D
  rw [show 3*D = ∑ _j : Fin 3, D by simp]
  apply Finset.sum_le_sum
  intro j _
  split
  · unfold D cycleError
    positivity
  · rename_i hij
    have he : ∀ i j : Fin 3, j ≠ i → j = i+1 ∨ i = j+1 := by decide
    rcases he i j hij with e|e
    · rw [e]
      exact cycle_affinity hp hq r i hsplit
    · rw [affinity_comm,e]
      exact cycle_affinity hp hq r j hsplit

end
open Lean Elab Command in
run_cmd do
  for result in #[``cycle_affinity,``cycle_code,``cycle_padded_distance] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
