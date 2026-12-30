import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalBase
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.DivergenceMI

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

def s := Real.sqrt 2 - 1
def q := 1 - Real.sqrt 2 / 2
def K := 1 / (Real.log 2 * q^2)
def star (d : ℝ) := d + (1-2*d)*s/2
def gamma (eg : Bool) : ℝ := if eg then 2 else 1
def slope (d : ℝ) := log2 ((1-d)/d)
def slack (d : ℝ) (t : Atom) :=
  costs dHam Global.fair t 5 - (1-binaryEntropy d) + slope d * (costs dHam Global.fair t 2 - d)
def improvement (d : ℝ) (t : Atom) :=
  star d - (costs dHam Global.fair t 3 + costs dHam Global.fair t 4)/2 +
    (1-s)*(costs dHam Global.fair t 2 - d)

lemma sq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma rt_low : 1 < Real.sqrt 2 := by nlinarith [sq2,Real.sqrt_nonneg 2]
lemma rt_high : Real.sqrt 2 < 2 := by nlinarith [sq2]
lemma q_pos : 0 < q := by unfold q; linarith [rt_high]
lemma q_lt : q < 1/2 := by unfold q; linarith [rt_low]
lemma s_pos : 0 < s := by unfold s; linarith [rt_low]
lemma s_lt : s < 1 := by unfold s; linarith [rt_high]
lemma s_eq : s = 1-2*q := by unfold s q; ring
lemma q_sq : (1-q)^2 = 1/2 := by unfold q; nlinarith [sq2]
lemma qprod : 2*q*(1-q) = s := by rw [s_eq]; linarith [q_sq]
lemma K_pos : 0 < K := by have := logtwo; have := q_pos; unfold K; positivity
lemma gamma_pos (eg : Bool) : 0 < gamma eg := by cases eg <;> norm_num [gamma]
lemma slope_pos {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) : 0 < slope d :=
  div_pos (Real.log_pos (by rw [one_lt_div hd]; linarith)) logtwo

def rates (eg : Bool) (d Δ : ℝ) := {r : ℝ | ∃ u v a b,
  caps u v d a b ∈ raw dHam Global.fair eg ∧ (a+b)/2 ≤ star d-Δ ∧
  r = u+v-1+binaryEntropy d}
def sigma (eg : Bool) (d Δ : ℝ) := sInf (rates eg d Δ)
def Upper (eg : Bool) (d : ℝ) := ∀ ε > 0, ∃ δ > 0, ∀ Δ ∈ Ioo (0:ℝ) δ,
  sym (1-binaryEntropy d+(gamma eg*K+ε)*Δ^2) d (star d-Δ) ∈ raw dHam Global.fair eg
def Uniform (eg : Bool) (d : ℝ) := ∀ η > 0, ∃ C > 0, ∀ t : Atom,
  (eg = true → t ∈ fixed Global.fair Bool Bool Bool) →
  0 ≤ slack d t ∧ improvement d t ≤ (1+η)*Real.sqrt (slack d t/(gamma eg*K)) + C*slack d t

open Lean in
run_cmd do
  for n in #[``K_pos, ``slope_pos, ``qprod, ``Upper, ``Uniform, ``sigma] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
