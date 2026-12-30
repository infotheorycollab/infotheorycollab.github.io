import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Indices

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

def monoSign (U : Finset (Fin n)) (y : Word n) := ∏ j ∈ U, bitSign (y j)
def treeSign (t : DecisionTree n) (y : Word n) := bitSign (t.eval y)

lemma abs_monoSign (U : Finset (Fin n)) (y : Word n) : |monoSign U y| = 1 := by
  simp [monoSign,abs_prod,abs_bitSign]

/-- Repeated queries toggle the corresponding parity bit. -/
lemma toggle (U : Finset (Fin n)) (j : Fin n) :
    ∃ V : Finset (Fin n), V.card ≤ U.card + 1 ∧
      ∀ y, monoSign U y * bitSign (y j) = monoSign V y := by
  by_cases h : j ∈ U
  · refine ⟨U.erase j, (card_erase_le).trans (Nat.le_succ _), ?_⟩
    intro y
    unfold monoSign
    rw [← mul_prod_erase U (fun a => bitSign (y a)) h,
      mul_comm _ (bitSign (y j)), ← mul_assoc,bitSign_mul_self,one_mul]
  · refine ⟨insert j U, card_insert_le _ _, ?_⟩
    intro y
    simp [monoSign,h,mul_comm]

structure LinearTest (n : ℕ) where
  run : (Word n → ℝ) → ℝ
  add : ∀ f g, run (fun y => f y + g y) = run f + run g
  scale : ∀ (a : ℝ) f, run (fun y => a * f y) = a * run f

lemma LinearTest.split (L : LinearTest n) (f g h l : Word n → ℝ) :
    L.run (fun y => (f y + g y + h y - l y) / 2) =
      (L.run f + L.run g + L.run h - L.run l)/2 := by
  have he : (fun y => (f y + g y + h y - l y) / 2) =
      (fun y => (1/2:ℝ) * ((f y + g y + h y) + (-1:ℝ)* l y)) := by funext; ring
  rw [he, L.scale, L.add, L.add, L.add, L.scale]; ring

lemma four_halves {a b c d r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r)
    (hc : |c| ≤ r) (hd : |d| ≤ r) : |(a+b+c-d)/2| ≤ 2*r := by
  rw [abs_le] at *
  constructor <;> linarith

/-- A signed functional with small low-degree moments has small discrepancy on
every adaptive tree. This does not require pruning repeated queries. -/
theorem LinearTest.parityTree (L : LinearTest n) {err : ℝ} (he : 0 ≤ err)
    (h : ∀ U : Finset (Fin n), U.card ≤ q → |L.run (monoSign U)| ≤ err)
    (t : DecisionTree n) (U : Finset (Fin n)) (hd : U.card + t.depth ≤ q) :
    |L.run (fun y => monoSign U y * treeSign t y)| ≤ 2^t.depth * err := by
  induction t generalizing U with
  | leaf b =>
    simp only [treeSign,DecisionTree.eval, DecisionTree.depth,pow_zero,one_mul]
    simp_rw [mul_comm _ (bitSign b)]
    rw [L.scale,abs_mul,abs_bitSign,one_mul]
    exact h U (by simpa [DecisionTree.depth] using hd)
  | query j l r il ir =>
    simp only [DecisionTree.depth] at hd ⊢
    obtain ⟨V,hv,heq⟩ := toggle U j
    have eq : (fun y => monoSign U y * treeSign (.query j l r) y) =
        (fun y => (monoSign U y * treeSign l y + monoSign U y * treeSign r y +
          monoSign V y * treeSign l y - monoSign V y * treeSign r y)/2) := by
      funext y
      rw [← heq]
      cases hy : y j <;> simp [treeSign,DecisionTree.eval,hy] <;> ring
    have lift {a : ℝ} {d m : ℕ} (hle : d ≤ m) (ha : |a| ≤ 2^d * err) :
        |a| ≤ 2^m * err :=
      ha.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) he)
    rw [eq, L.split, pow_add,pow_one,mul_assoc]
    exact four_halves (lift (le_max_left _ _) (il U (by omega)))
      (lift (le_max_right _ _) (ir U (by omega))) (lift (le_max_left _ _) (il V (by omega)))
      (lift (le_max_right _ _) (ir V (by omega)))

theorem LinearTest.tree (L : LinearTest n) {err : ℝ} (he : 0 ≤ err)
    (h : ∀ U : Finset (Fin n), U.card ≤ q → |L.run (monoSign U)| ≤ err)
    (t : DecisionTree n) (hd : t.depth ≤ q) :
    |L.run (treeSign t)| ≤ 2^q * err := by
  have hv := L.parityTree he h t ∅ (by simpa using hd)
  simpa [monoSign] using hv.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) he)

open Lean in
run_cmd do
  for nm in #[``abs_monoSign, ``toggle, ``LinearTest.split, ``four_halves, ``LinearTest.parityTree, ``LinearTest.tree] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
