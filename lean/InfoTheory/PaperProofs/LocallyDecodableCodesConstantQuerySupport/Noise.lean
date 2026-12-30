import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Cancellation
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.DecoderBound

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {t : ℕ} {r θ η : ℝ}

lemma MixParams.abs_mixed (M : MixParams q t r θ) (R : Law (Word n)) (x y : Word n)
    (j : Fin n) : |mixed M.a M.b M.c (level R) x y j| ≤ 1 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg M.an,abs_bitSign,mul_one]
  linarith [M.total,abs_adjust M.bn M.cn R y j]

def MixParams.channel (M : MixParams q t r θ) (R : Law (Word n)) (J : Finset (Fin n))
    (x y : Word n) : Law (Word n) :=
  (Law.signsOf _ (M.abs_mixed R x y)).map (masked J false)

def MixParams.noise (M : MixParams q t r θ) (R P Q : Law (Word n)) (J : Finset (Fin n)) :=
  P.bind (fun x => Q.bind (M.channel R J x))

lemma MixParams.noise_moment (M : MixParams q t r θ) (R P Q : Law (Word n)) (J U : Finset (Fin n)) :
    (M.noise R P Q J).avg (monoSign U) =
      response M.a M.b M.c (level R) P Q (U \ J) := by
  simp only [noise,Law.bind,channel,Law.map,mono_masked,bitSign_false,one_pow,one_mul,
    Law.signsOf_prod,response]

def Small (t : ℕ) (η : ℝ) (P Q : Law (Word n)) (J : Finset (Fin n)) :=
  ∀ U : Finset (Fin n), Disjoint U J → U.card ≤ t →
    |(LinearTest.diff P Q).run (monoSign U)| ≤ 2*η

theorem MixParams.noisyTree (M : MixParams q t r θ)
    (P Q : Law (Word n)) (J : Finset (Fin n)) (he : 0 ≤ η) (h : Small t η P Q J)
    (tree : DecisionTree n) (hd : tree.depth ≤ q) :
    let R := midpoint P Q
    |(LinearTest.diff (M.noise R P Q J) (M.noise R Q P J)).run (treeSign tree)| ≤
      θ + 2^q * (6*η) := by
  intro R
  apply transfer _ P Q J (by positivity) M.cost _ tree hd
  intro U hu
  simp only [LinearTest.diff,M.noise_moment]
  apply M.cancel P Q (U \ J) ((card_le_card sdiff_subset).trans hu) he
  intro S hS hs
  exact h S (Disjoint.mono_left hS sdiff_disjoint) hs

open Lean in
run_cmd do
  for nm in #[``MixParams.abs_mixed, ``MixParams.noise_moment, ``MixParams.noisyTree] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
