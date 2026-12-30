import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSelectiveMoment

/-! Match the computable row score with a product of one-layer moments. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

variable {n T B D : ℕ}
variable {row : Fin n → Fin D → Fin B → Fin T} {G : Fin n → Fin n → Fin D → Prop}

theorem row_clean_iff (hg : Groups row G)
    (A : Finset (Fin n)) (i : Fin n) (x : Fin n → Fin D → Fin B) (j : Fin D) :
    row i j (x i j) ∈ clean (pools (layers row) x) A i ↔
    clearBit G A i j (fun k => x k j) = true := by
  rw [clear_iff]
  simp only [clean, pools, layers, mem_filter, mem_univ, true_and, mem_image,
    disjoint_left, mem_erase]
  constructor
  · rintro ⟨_,hd⟩ k hk hki hgk he
    exact hd ⟨hki,j,((hg i k j j _ _).mpr ⟨rfl,he.symm,hgk⟩).symm⟩ hk
  · intro hd
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro k ⟨hki,l,hl⟩ hs
    obtain ⟨rfl,he,hgk⟩ := (hg i k j l _ _).mp hl.symm
    exact hd k hs hki hgk he.symm

theorem layer_score (hg : Groups row G) (A : Finset (Fin n)) (i : Fin n)
    (x : Fin n → Fin D → Fin B) (b : Fin T → Bool)
    (v : Fin T → Bool → ℝ) (w : Fin D → Bool → ℝ)
    (hvw : ∀ j y, v (row i j (x i j)) y = w j y) :
    (∑ t ∈ clean (pools (layers row) x) A i, v t (b t)) =
      ∑ j, maskWeight G A i w j (fun k => x k j) (b (row i j (x i j))) := by
  let f (j : Fin D) := row i j (x i j)
  have hinj : Function.Injective f := fun j l h => (hg.aligned i i j l _ _ h).1
  have he : clean (pools (layers row) x) A i =
      (univ.filter fun j => clearBit G A i j (fun k => x k j)).image f := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      have hh : t ∈ layers row i (x i) := (mem_filter.mp (mem_filter.mp ht).2.1).2
      obtain ⟨j,_,rfl⟩ := mem_image.mp hh
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(row_clean_iff hg _ _ _ _).mp ht⟩,rfl⟩
    · rw [card_image_of_injective _ hinj, clean_layers hg]
  rw [he,sum_image hinj.injOn,sum_filter]
  simp only [maskWeight,f,hvw]

theorem signed_layer_score (hg : Groups row G) (S : Finset (Fin n)) (i : Fin n)
    (x : Fin n → Fin D → Fin B) (b : Fin T → Bool) (a : ℝ) :
    a*(signedCount (pools (layers row) x) b S i:ℝ) =
      ∑ j, maskWeight G S i (fun _ y => if y then a else -a) j
        (fun k => x k j) (b (row i j (x i j))) := by
  rw [← layer_score hg S i x b (fun _ y => if y then a else -a) _ (fun _ _ => rfl)]
  unfold signedCount
  rw [Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro t _
  cases b t <;> simp

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``layer_score, ``signed_layer_score] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
