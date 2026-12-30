import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseOrders

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s : ℕ} (D : Instance s)

def lengthNat := (D.N:ℝ)*D.m

def bitRate (M : ℕ) := log M / (lengthNat D * log 2)

def listRate := (∑ j, log (D.P.ell j))/(D.m*log 2)
def menuNat := log D.P.A / lengthNat D
def ambiguityNat := log D.P.L / lengthNat D

def fixedSlack (s d : ℕ) (ε C τ k : ℝ) := 2*ε*log 2 + s*τ + 2*(s*d*C)/k

def remainderRate (C τ k : ℝ) (d : ℕ) :=
  log (Fintype.card (Orders s)) / lengthNat D +
  (d:ℝ)*(2+s*2)/D.m +
  s*((d+1:ℝ)*C/D.N + menuNat D + (log 2+2)/D.m + ambiguityNat D) +
  C/τ*(k*(s*menuNat D)+(s:ℝ)*d*2/D.m)

lemma normalize (p ε C τ k : ℝ) (d : ℕ) (hm : 0 < D.m) (hn : 0 < D.N)
    (ht : 0 < τ) (hk : 0 < k) :
    (log (Fintype.card (Orders s)) + finiteCost D.P p ε C τ k d)/(lengthNat D*log 2) =
      depth p s + listRate D + (fixedSlack s d ε C τ k + remainderRate D C τ k d)/log 2 := by
  unfold finiteCost listRate fixedSlack remainderRate menuNat ambiguityNat lengthNat
  have := ln2
  field_simp
  ring

lemma small_slack {η C : ℝ} (hη : 0 < η) (hc : 0 ≤ C) (s d : ℕ) :
    ∃ τ k : ℝ, 0 < τ ∧ 0 < k ∧ fixedSlack s d (η/8) C τ k < η*log 2 := by
  have := ln2
  let u := η*log 2/4
  have hu : 0 < u := by unfold u; positivity
  let τ := u/((s:ℝ)+1)
  have ht : 0 < τ := by unfold τ; positivity
  let k := 2*(s*d*C)/u+1
  have hk : 0 < k := by unfold k; positivity
  have he : (s:ℝ)*τ < u := by
    unfold τ; rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; linarith
  have he' : 2*(s*d*C)/k < u := by
    rw [div_lt_iff₀ hk]
    unfold k
    rw [mul_add,mul_div_cancel₀ _ hu.ne']
    linarith
  refine ⟨τ,k,ht,hk,?_⟩
  unfold fixedSlack
  unfold u at he he' hu
  linarith


open Lean in
run_cmd do
  for n in #[``normalize, ``small_slack] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
