import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainConfig
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexFiniteRisk

/-! The finite chain decoder, its error exponents, and score bounds. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig

open Finset
open scoped Classical
variable {θ p x β : ℝ} (K : ChainConfig θ p x β) {n J R B : ℕ}

instance : NeZero K.s := ⟨K.hs.ne'⟩

def testCount (J R B : ℕ) := (R*K.s)*((J+1)*B)

def design (g : Fin n → Fin (J*K.s)) (a : Fin n → Fin (R*K.s) → Fin B) :
    Fin (K.testCount J R B) → Finset (Fin n) :=
  pools (layers (chainRow g)) a

def decoder (g : Fin n → Fin (J*K.s)) (a : Fin n → Fin (R*K.s) → Fin B) :=
  decode (K.design g a) (chainWeights g K.w) (groupID g) (J*K.s) (R*K.s)
    (K.τ*(R*K.s:ℕ)) K.c

noncomputable def success (g : Fin n → Fin (J*K.s)) (a : Fin n → Fin (R*K.s) → Fin B)
    (S : Finset (Fin n)) :=
  originalSuccessAt p (K.design g a) (fun U b => if U = K.decoder g a b then 1 else 0) S

noncomputable def first (H : Prop) := initPenalty p x K.ε K.z K.s K.w K.τ (K.η*K.C) H

noncomputable def last (H : Prop) := penalty p K.u (Real.exp (-(x+K.d))) K.c K.η H

noncomputable def risk (D n k budget : ℕ) :=
  2/(n+1:ℝ) + 3/(budget+1:ℝ) *
    ((k:ℝ)*Real.exp (-(D:ℝ)*K.first True) + (n-k:ℕ)*Real.exp (-(D:ℝ)*K.first False)) +
    ((k:ℝ)*Real.exp (-(D:ℝ)*K.last True) + (n-k:ℕ)*Real.exp (-(D:ℝ)*K.last False))

theorem success_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (g : Fin n → Fin (J*K.s))
    (a : Fin n → Fin (R*K.s) → Fin B) (S : Finset (Fin n)) : 0 ≤ K.success g a S := by
  unfold success originalSuccessAt
  apply sum_nonneg
  intro b _
  apply mul_nonneg
  · apply prod_nonneg
    intro j _
    unfold noisyRowMass
    split
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  · change (0:ℝ) ≤ if S = K.decoder g a b then 1 else 0
    split <;> norm_num

theorem bounded (g : Fin n → Fin (J*K.s)) (i : Fin n) (t : Fin (K.testCount J R B))
    (y : Bool) : |(chainWeights (B := B) (R := R) g K.w i t y:ℝ)| ≤ K.C := by
  unfold chainWeights atLayer
  exact K.hw _ y

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig in
run_cmd do
  for result in [``success_nonneg,``bounded] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
