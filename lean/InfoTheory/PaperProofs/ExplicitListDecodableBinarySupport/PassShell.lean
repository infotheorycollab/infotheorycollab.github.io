import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassChannel
import InfoTheory.PaperProofs.GvBinaryEliasBassalygoRate

/-! Uniform shells give deterministic error weight and avoid concentration. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Finset Real Known

abbrev Bits (m : ℕ) := Fin m → Fin 2

structure Schedule (I : Type) (m : ℕ) where
  r : I → ℕ
  bound : ∀ i, r i ≤ m

variable {I A C : Type} [Fintype I] [Fintype A] {m : ℕ}

lemma shell_card (a : Bits m) (r : ℕ) : (hammingSphere a r).card = m.choose r := by
  rw [card_hammingSphere];simp

variable (φ : I → A → Bits m) (S : Schedule I m)

def shell : Channel I A (Bits m) where
  W i a y := if y ∈ hammingSphere (φ i a) (S.r i) then 1/(m.choose (S.r i):ℝ) else 0
  nonneg := by intros;split <;> positivity
  total i a := by
    rw [Fintype.sum_ite_mem,sum_const,nsmul_eq_mul,shell_card]
    have hc : (0:ℝ) < m.choose (S.r i) := by exact_mod_cast Nat.choose_pos (S.bound i)
    field_simp

def distance (x : I → A) (y : I → Bits m) := ∑ i, hammingDistVec (φ i (x i)) (y i)

lemma shell_distance {x : I → A} {y : I → Bits m}
    (h : 0 < (shell φ S).prob x y) : distance φ x y = ∑ i, S.r i := by
  refine sum_congr rfl fun i hi => ?_
  have hn := (Finset.prod_ne_zero_iff.mp h.ne') i hi
  have hm : y i ∈ hammingSphere (φ i (x i)) (S.r i) := by
    by_contra he
    simp [shell,he] at hn
  exact (mem_filter.mp hm).2

lemma shell_mean (Z : Rule I A (Bits m)) (i : I) :
    (shell φ S).mean Z i ≤ (2:ℝ)^m * (1/(m.choose (S.r i):ℝ))*Z.size/Fintype.card A := by
  classical
  have hc : (Fintype.card (Bits m):ℝ) = 2^m := by simp [Bits,Fintype.card_fun]
  rw [← hc]
  exact Channel.mean_bound _ _ (by positivity) fun a b => by
    simp only [shell];split <;> first | exact le_rfl | positivity

def effective (m : ℕ) (Z : Rule I A (Bits m)) :=
  (log (Fintype.card A)-log Z.size)/(m*log 2)

def delta (m : ℕ) (η : ℝ) := (m+1:ℝ)*exp (-(m:ℝ)*log 2*η)

lemma delta_pos (m : ℕ) (η : ℝ) : 0 < delta m η := by unfold delta;positivity

lemma shell_drop [Nonempty A] (Z : Rule I A (Bits m)) (hz : 0 < Z.size)
    (hm : 0 < m) (i : I) {η : ℝ}
    (hη : c ((S.r i:ℝ)/m) + η ≤ effective m Z) :
    (shell φ S).mean Z i ≤ delta m η := by
  have ha : (0:ℝ) < Fintype.card A := by positivity
  have hh : (0:ℝ) < m.choose (S.r i) := by exact_mod_cast Nat.choose_pos (S.bound i)
  have hc := GvBinaryEliasBassalygoRate.log_choose_ge_binEntropy hm (S.bound i)
  have hu := ln2
  rw [effective,le_div_iff₀ (by positivity),c,h] at hη
  have hi := (div_mul_cancel₀ (binEntropy ((S.r i:ℝ)/m)) hu.ne')
  refine (shell_mean φ S Z i).trans ?_
  rw [← log_le_log_iff (by positivity) (delta_pos m η)]
  rw [log_div (by positivity) ha.ne', log_mul (by positivity) hz.ne',
    log_mul (by positivity) (by positivity),log_pow,log_div one_ne_zero hh.ne',log_one,
    delta,log_mul (by positivity) (exp_pos _).ne',log_exp]
  linarith only [hη,hc,congrArg (fun z => (m:ℝ)*z) hi]

open Lean in
run_cmd do
  for n in #[``Bits, ``Schedule, ``shell_card, ``shell, ``distance,
      ``shell_distance, ``shell_mean, ``effective, ``delta, ``delta_pos,
      ``shell_drop] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
