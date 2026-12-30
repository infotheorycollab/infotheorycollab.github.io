import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerCollisions
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexColumnExpansion

/-! Uniform expansion of a layered design. Spatial positions may change
the test index, provided equal test indices imply equal layer and bucket. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {n T D B : ℕ}

def layers (row : Fin n → Fin D → Fin B → Fin T) (i : Fin n) (a : Fin D → Fin B) :=
  univ.image fun j => row i j (a j)

def Aligned (row : Fin n → Fin D → Fin B → Fin T) : Prop :=
  ∀ i k j l a b, row i j a = row k l b → j = l ∧ a = b

theorem collision_subset {row : Fin n → Fin D → Fin B → Fin T} (hr : Aligned row)
    (M : Finset (Fin n)) (f : Bool) (x : Fin n → Fin D → Fin B)
    (i : Fin n) (a : Fin D → Fin B) :
    affected (pools (layers row) (Function.update x i a)) (earlier f M i) i ⊆
      (univ.filter fun j => a j ∈ M.image (fun k => x k j)).image (fun j => row i j (a j)) := by
  intro r h
  obtain ⟨ha,k,hk,hki,hb⟩ := affected_iff.mp h
  rw [Function.update_self] at ha
  rw [Function.update_of_ne hki] at hb
  obtain ⟨j,_,hj⟩ := mem_image.mp ha
  obtain ⟨l,_,hl⟩ := mem_image.mp hb
  obtain ⟨rfl,hb⟩ := hr i k j l _ _ (hj.trans hl.symm)
  exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ j,
    mem_image.mpr ⟨k,(mem_filter.mp hk).1,hb.symm⟩⟩,hj⟩

theorem layered_expansion_probability [Nonempty (Fin B)]
    {row : Fin n → Fin D → Fin B → Fin T} (hr : Aligned row)
    (active : Finset (Fin n)) {budget h : ℕ} {η ρ : ℝ}
    (hb : (budget:ℝ) ≤ B*ρ) (hh : (h:ℝ) ≤ η*D/2) (hρ : 0 ≤ ρ)
    (hsmall : (n+1:ℝ)^9*(2^D*ρ^h) ≤ 1) :
    weight (fun x => ¬Expands (pools (layers row) x) active D budget η) ≤
      (Fintype.card (Fin n → Fin D → Fin B):ℝ)*(2/(n+1:ℝ)) := by
  classical
  apply expansion_probability _ _ _ _ _ (by positivity) hsmall
  intro M hm f i x
  let W j := M.image fun k => x k j
  have hw (j) : ((W j).card:ℝ) ≤ B*ρ :=
    le_trans (by exact_mod_cast (card_image_le.trans hm : (W j).card ≤ budget)) hb
  refine le_trans ?_ (collision_tail W hρ hw h)
  unfold weight
  apply sum_le_sum
  intro a _
  split
  · rename_i he
    have hc := (card_le_card (collision_subset hr M f x i a)).trans card_image_le
    have hz : h ≤ (univ.filter fun j => a j ∈ W j).card :=
      Nat.le_trans (by exact_mod_cast hh.trans he) hc
    simp [hz]
  · split <;> norm_num

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``layered_expansion_probability
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
