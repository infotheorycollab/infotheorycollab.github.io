import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Comparison
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Bernoulli

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

lemma Law.comm {α β : Type} [Fintype α] (P : Law α) (Q : Law β) (f : α → β → ℝ) :
    P.avg (fun x => Q.avg (f x)) = Q.avg (fun y => P.avg (fun x => f x y)) := by
  let I (i x : α) : ℝ := if i = x then 1 else 0
  have h (g : α → ℝ) : P.avg g = ∑ i, P.avg (I i) * g i := by
    have hg : g = (fun x => ∑ i, I i x * g i) := by funext x; simp [I]
    conv => lhs; rw [hg]
    rw [P.sum]
    exact sum_congr rfl (fun i _ => P.mul _ _)
  rw [h]
  simp_rw [h (fun x => f x _)]
  rw [Q.sum]
  exact sum_congr rfl (fun _ _ => (Q.scale _ _).symm)

def midpoint {α : Type} (P Q : Law α) : Law α where
  avg f := (P.avg f + Q.avg f)/2
  const c := by rw [P.const,Q.const]; ring
  add f g := by rw [P.add,Q.add]; ring
  scale a f := by rw [P.scale,Q.scale]; ring
  mono h := by linarith [P.mono h,Q.mono h]

def coord (j : Fin n) (x : Word n) := bitSign (x j)
def level (P : Law (Word n)) (j : Fin n) := P.avg (coord j)

lemma abs_level (P : Law (Word n)) (j : Fin n) : |level P j| ≤ 1 :=
  P.bound (fun _ => (abs_bitSign _).le)

def adjust (b c : ℝ) (m : Fin n → ℝ) (x : Word n) (j : Fin n) :=
  b * bitSign (x j) - c * m j

def mixed (a b c : ℝ) (m : Fin n → ℝ) (x y : Word n) (j : Fin n) :=
  a * bitSign (x j) + adjust b c m y j

lemma mixed_swap (a b c : ℝ) (m : Fin n → ℝ) (x y : Word n) :
    mixed a b c m x y = mixed b a c m y x := by
  funext j
  simp only [mixed,adjust]
  ring

def response (a b c : ℝ) (m : Fin n → ℝ) (P Q : Law (Word n)) (U : Finset (Fin n)) :=
  P.avg (fun x => Q.avg (fun y => ∏ j ∈ U, mixed a b c m x y j))

lemma response_swap (a b c : ℝ) (m : Fin n → ℝ) (P Q : Law (Word n)) (U : Finset (Fin n)) :
    response a b c m P Q U = response b a c m Q P U := by
  unfold response
  rw [Law.comm]
  simp_rw [mixed_swap a b]

def shifted (b c : ℝ) (m : Fin n → ℝ) (Q : Law (Word n)) (U : Finset (Fin n)) :=
  Q.avg (fun y => ∏ j ∈ U, adjust b c m y j)

lemma response_sum (a b c : ℝ) (m : Fin n → ℝ) (P Q : Law (Word n)) (U : Finset (Fin n)) :
    response a b c m P Q U = ∑ S ∈ U.powerset,
      a^S.card * P.avg (monoSign S) * shifted b c m Q (U \ S) := by
  unfold response mixed
  simp_rw [prod_add,prod_mul_distrib,prod_const]
  simp only [Law.sum,Law.scale,Law.mul]
  rfl

def coeff (a b c : ℝ) (m : Fin n → ℝ) (R : Law (Word n)) (U S : Finset (Fin n)) :=
  a^S.card * shifted b c m R (U \ S) - b^S.card * shifted a c m R (U \ S)

/-- Antisymmetrizing first reduces the three-way expansion to one subset sum. -/
lemma response_diff (a b c : ℝ) (m : Fin n → ℝ) (P Q : Law (Word n)) (U : Finset (Fin n)) :
    (response a b c m P Q U - response a b c m Q P U)/2 =
      ∑ S ∈ U.powerset, coeff a b c m (midpoint P Q) U S *
        (LinearTest.diff P Q).run (monoSign S) := by
  let R := midpoint P Q
  have h : (response a b c m P Q U - response a b c m Q P U)/2 =
      (response a b c m P R U - response a b c m Q R U -
       response b a c m P R U + response b a c m Q R U)/2 := by
    rw [response_swap b a c m P R,response_swap b a c m Q R]
    simp only [response,R,midpoint,Law.div,Law.add]
    ring
  rw [h]
  simp only [response_sum,← sum_sub_distrib,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro S _
  unfold coeff R LinearTest.diff
  ring

open Lean in
run_cmd do
  for nm in #[``Law.comm, ``abs_level, ``mixed_swap, ``response_swap, ``response_sum, ``response_diff] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
