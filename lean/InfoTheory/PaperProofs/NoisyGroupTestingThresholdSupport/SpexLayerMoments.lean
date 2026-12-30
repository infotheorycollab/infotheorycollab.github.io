import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexMarginal
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerClean

/-! Factor the noisy response and random columns jointly across layers. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

noncomputable section

variable {n T B D : ℕ}
variable {row : Fin n → Fin D → Fin B → Fin T} {G : Fin n → Fin n → Fin D → Prop}

def hit (G : Fin n → Fin n → Fin D → Prop) (S : Finset (Fin n)) (i : Fin n)
    (j : Fin D) (a : Fin n → Fin B) : Bool :=
  decide (∃ k ∈ S, G i k j ∧ a i = a k)

theorem hit_eq (hg : Groups row G) (S : Finset (Fin n)) (i : Fin n)
    (j : Fin D) (x : Fin n → Fin D → Fin B) :
    decide ((pools (layers row) x (row i j (x i j))) ∩ S).Nonempty =
      hit G S i j (fun k => x k j) := by
  unfold hit
  apply decide_eq_decide.mpr
  simp only [Finset.Nonempty, mem_inter, pools, mem_filter, mem_univ, true_and,
    layers, mem_image]
  constructor
  · rintro ⟨k,⟨l,hl⟩,hk⟩
    obtain ⟨rfl,he,hgk⟩ := (hg i k j l _ _).mp hl.symm
    exact ⟨k,hk,hgk,he⟩
  · rintro ⟨k,hk,hgk,he⟩
    exact ⟨k,⟨j,((hg i k j j _ _).mpr ⟨rfl,he,hgk⟩).symm⟩,hk⟩

def bitMass (p : ℝ) (hit y : Bool) : ℝ := if y = hit then 1-p else p

def layerMoment (p : ℝ) (G : Fin n → Fin n → Fin D → Prop) (S : Finset (Fin n))
    (i : Fin n) (w : Fin D → (Fin n → Fin B) → Bool → ℝ) (j : Fin D) :=
  ∑ a : Fin n → Fin B, ∑ y, bitMass p (hit G S i j a) y * Real.exp (w j a y)

theorem joint_moment (hg : Groups row G) (p : ℝ) (S : Finset (Fin n))
    (i : Fin n) (w : Fin D → (Fin n → Fin B) → Bool → ℝ) :
    (∑ x : Fin n → Fin D → Fin B, ∑ b : Fin T → Bool,
        (∏ t, noisyRowMass p (pools (layers row) x t) S (b t)) *
          Real.exp (∑ j, w j (fun k => x k j) (b (row i j (x i j))))) =
      ∏ j, layerMoment p G S i w j := by
  let e : (Fin n → Fin D → Fin B) ≃ (Fin D → Fin n → Fin B) :=
    ⟨Function.swap,Function.swap,fun _ => rfl,fun _ => rfl⟩
  unfold layerMoment
  rw [Fintype.prod_sum (fun j (a : Fin n → Fin B) =>
    ∑ y, bitMass p (hit G S i j a) y * Real.exp (w j a y))]
  apply Fintype.sum_equiv e
  intro x
  have hf : Function.Injective (fun j => row i j (x i j)) :=
    fun j l h => (hg.aligned i i j l _ _ h).1
  rw [marginal_moment p _ S hf (fun j => w j (fun k => x k j))]
  simp only [noisyRowMass,hit_eq hg, bitMass,e,Equiv.coe_fn_mk]

end

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``joint_moment
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
