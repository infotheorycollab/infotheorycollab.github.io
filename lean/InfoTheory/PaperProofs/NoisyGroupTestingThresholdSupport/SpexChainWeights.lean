import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainClear

/-! The initializer reads the layer from the public row label. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
variable {n J B R s : ℕ} [NeZero s]

def atLayer (g : Fin n → Fin (J*s)) (w : ℕ → Bool → ℚ) (i : Fin n)
    (j : Fin (R*s)) := w (offset (groupID g i) (residue j)).val

def chainWeights (g : Fin n → Fin (J*s)) (w : ℕ → Bool → ℚ) (i : Fin n)
    (t : Fin ((R*s)*((J+1)*B))) := atLayer g w i (finProdFinEquiv.symm t).1

theorem chain_read (g : Fin n → Fin (J*s)) (w : ℕ → Bool → ℚ) (i : Fin n)
    (j : Fin (R*s)) (a : Fin B) (y : Bool) :
    chainWeights g w i (chainRow g i j a) y = atLayer g w i j y := by
  simp [chainWeights,chainRow]

noncomputable def avgGain (p x : ℝ) (s : ℕ) (w : ℕ → Bool → ℚ) :=
  (∑ j ∈ range s, weightedGain p x s w j) / s

theorem layer_gain_sum (p x ε z : ℝ) (s : ℕ) [NeZero s] (w : ℕ → Bool → ℚ) (a : ℕ) :
    (∑ j : Fin (R*s), z*(ε-weightedGain p x s w (offset a (residue j)).val)) =
      ((R*s:ℕ):ℝ)*z*(ε-avgGain p x s w) := by
  rw [offset_sum (R := R) a (fun u : Fin s => z*(ε-weightedGain p x s w u.val))]
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range,avgGain,Nat.cast_mul]
  have hs : (s:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  field_simp
  <;> ring

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``chain_read,``layer_gain_sum] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
