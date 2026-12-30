import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexClearChance
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerExpansion
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerType

/-! Exact untainted-degree law for fixed support in layered designs. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

variable {n T B D : ℕ}

def Groups (row : Fin n → Fin D → Fin B → Fin T) (G : Fin n → Fin n → Fin D → Prop) : Prop :=
  ∀ i k j l a b, row i j a = row k l b ↔ j = l ∧ a = b ∧ G i k j

theorem Groups.aligned {row : Fin n → Fin D → Fin B → Fin T} {G}
    (hg : Groups row G) : Aligned row := by
  intro i k j l a b h
  obtain ⟨hj,ha,_⟩ := (hg i k j l a b).mp h
  exact ⟨hj,ha⟩

noncomputable def donors (G : Fin n → Fin n → Fin D → Prop)
    (S : Finset (Fin n)) (i : Fin n) (j : Fin D) :=
  S.filter fun k => k ≠ i ∧ G i k j

noncomputable def clearBit (G : Fin n → Fin n → Fin D → Prop)
    (S : Finset (Fin n)) (i : Fin n) (j : Fin D) (a : Fin n → Fin B) :=
  decide (∀ k ∈ donors G S i j, a k ≠ a i)

variable {row : Fin n → Fin D → Fin B → Fin T} {G : Fin n → Fin n → Fin D → Prop}

theorem clean_layers (hg : Groups row G) (S : Finset (Fin n))
    (i : Fin n) (x : Fin n → Fin D → Fin B) :
    (clean (pools (layers row) x) S i).card =
      (univ.filter fun j => clearBit G S i j (fun k => x k j)).card := by
  let f (j : Fin D) := row i j (x i j)
  have hinj : Function.Injective f := fun j l h => (hg.aligned i i j l _ _ h).1
  rw [← card_image_of_injective _ hinj]
  congr 1
  ext t
  simp only [clean, pools, layers, mem_filter, mem_univ, true_and, mem_image,
    disjoint_left, mem_erase, clearBit, decide_eq_true_eq, donors, f]
  constructor
  · rintro ⟨⟨j,rfl⟩,hd⟩
    refine ⟨j,?_,rfl⟩
    rintro k ⟨hs,hki,hgk⟩ he
    exact hd ⟨hki,j,((hg i k j j _ _).mpr ⟨rfl,he.symm,hgk⟩).symm⟩ hs
  · rintro ⟨j,hd,rfl⟩
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro k ⟨hki,l,hl⟩ hs
    obtain ⟨rfl,he,hgk⟩ := (hg i k j l _ _).mp hl.symm
    exact hd k ⟨hs,hki,hgk⟩ he.symm

/-- The per-layer probability is exact for each fixed support, including
the correction for the receiver itself. -/
theorem clean_type_probability [Nonempty (Fin B)] (hg : Groups row G)
    (S : Finset (Fin n)) (i : Fin n) {δ x : ℝ} (hx : 0 < x)
    (hu : ∀ j, Near ((1-1/(B:ℝ))^(donors G S i j).card) (Real.exp (-x)) δ)
    (Y : ℕ) (hY : Y ≤ D) :
    weight (fun a => (clean (pools (layers row) a) S i).card = Y) ≤
      (Fintype.card (Fin n → Fin D → Fin B):ℝ) *
        Real.exp (D*δ - D*binaryKL ((Y:ℝ)/D) (Real.exp (-x))) := by
  have hp : Real.exp (-x) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
  have h (j : Fin D) : weight (fun a : Fin n → Fin B => clearBit G S i j a = true) =
      (Fintype.card (Fin n → Fin B):ℝ)*(1-1/(B:ℝ))^(donors G S i j).card := by
    have hi : i ∉ donors G S i j := by simp [donors]
    simpa only [clearBit, decide_eq_true_eq] using clear_chance (B := B) _ _ hi
  have ht := near_type_le (clearBit G S i) hp hu h Y hY
  let e : (Fin n → Fin D → Fin B) ≃ (Fin D → Fin n → Fin B) :=
    ⟨Function.swap,Function.swap,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e]
  refine le_trans (le_of_eq ?_) ht
  unfold weight
  apply Fintype.sum_equiv e
  intro a
  simp only [clean_layers hg, e, Equiv.coe_fn_mk]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``clean_layers, ``clean_type_probability] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
