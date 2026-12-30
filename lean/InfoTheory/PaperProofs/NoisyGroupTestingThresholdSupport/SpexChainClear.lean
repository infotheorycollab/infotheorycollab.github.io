import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexBandLoad
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSparseLoad
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexInitializerWeights

/-! Uniform bounds including the first and last compartments of the chain. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
variable {s J R n B m : ℕ} [NeZero s]

theorem chain_clear {x δ : ℝ} (hb : 1 < B) (hx : 0 ≤ x) (hd : 0 ≤ δ)
    (hm : (m:ℝ)/(B-1:ℝ) ≤ (x+δ)/s)
    {g : Fin n → Fin (J*s)} {S : Finset (Fin n)} (h : Balanced g S m)
    (i : Fin n) (j : Fin (R*s)) :
    let t := load x s (offset (groupID g i) (residue j)).val
    let P := past g S i
    Real.exp (-(x+δ)) ≤ clearProb B (sameBand g) S i j ∧
    Real.exp (t-x-δ) ≤ clearProb B (sameBand g) P i j ∧
    Real.exp (-(t+δ)) ≤ clearProb B (sameBand g) (S \ P) i j := by
  intro t P
  let u := offset (groupID g i) (residue j)
  have hs := NeZero.pos s
  have hs' : (s:ℝ) ≠ 0 := by positivity
  obtain ⟨ha,hp,hf⟩ := donor_bounds h i j
  have he : (s:ℝ)*(x/s) = x := by field_simp
  have hu := u.isLt
  have ht : t = ((u.val:ℝ)+1)*(x/s) := rfl
  refine ⟨?_,?_,?_⟩
  · have hh := sparse_clear hb hx hd hs hm le_rfl ha
    rw [he] at hh
    exact hh
  · have hh := sparse_clear hb hx hd hs hm (by omega : s-1-u.val ≤ s) hp
    have he' : -(((s-1-u.val:ℕ):ℝ)*(x/s)+δ) = t-x-δ := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,ht]
      linarith only [he]
    rw [he'] at hh
    exact hh
  · have hh := sparse_clear hb hx hd hs hm hu hf
    rw [Nat.cast_succ,← ht] at hh
    exact hh

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``chain_clear
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
