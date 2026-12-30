import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexExposure
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedType

/-! Independent uniform layers mapped to a Bernoulli cube. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {D : ℕ}

theorem weight_compl (P : Ω → Prop) :
    weight (fun ω => ¬P ω) = (Fintype.card Ω:ℝ) - weight P := by
  rw [eq_sub_iff_add_eq]
  unfold weight
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ω : Ω, (1:ℝ) := by
      apply sum_congr rfl
      intro ω _
      by_cases h : P ω <;> simp [h]
    _ = _ := by simp

theorem weight_mono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) : weight P ≤ weight Q := by
  unfold weight
  apply sum_le_sum
  intro x _
  by_cases hp : P x
  · simp [hp,h _ hp]
  · simp only [if_neg hp]
    split <;> norm_num

theorem weight_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Ω → Prop) :
    weight (fun x : ι → Ω => ∀ i, P i (x i)) = ∏ i, weight (P i) := by
  unfold weight
  rw [Fintype.prod_sum (fun i x => if P i x then (1:ℝ) else 0)]
  apply sum_congr rfl
  intro x _
  by_cases hx : ∀ i, P i (x i)
  · rw [if_pos hx, prod_eq_one (fun i _ => by simp [hx i])]
  · rw [if_neg hx]
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem layer_law (J : Fin D → Ω → Bool) (u : Fin D → ℝ)
    (h : ∀ j, weight (fun x => J j x = true) = (Fintype.card Ω:ℝ)*u j)
    (b : Fin D → Bool) :
    weight (fun x : Fin D → Ω => (fun j => J j (x j)) = b) =
      (Fintype.card (Fin D → Ω):ℝ) * bernoulliCubeMass u b := by
  let P (j : Fin D) (x : Ω) := J j x = b j
  have hp (j) : weight (P j) = (Fintype.card Ω:ℝ)*(if b j then u j else 1-u j) := by
    unfold P
    cases b j
    · have he : (fun x => J j x = false) = (fun x => ¬J j x = true) := by
        funext x
        simp
      rw [he, weight_compl, h]
      simp
      ring
    · simp [h]
  have he : (fun x : Fin D → Ω => (fun j => J j (x j)) = b) =
      (fun x => ∀ j, P j (x j)) := by
    funext x
    exact propext funext_iff
  rw [he,weight_pi]
  simp_rw [hp]
  rw [prod_mul_distrib]
  simp [bernoulliCubeMass, Fintype.card_fun]

theorem weight_mapping {ι : Type*} [Fintype ι] (f : Ω → ι) (P : ι → Prop) :
    weight (fun x => P (f x)) = ∑ i, if P i then weight (fun x => f x = i) else 0 := by
  unfold weight
  rw [← sum_fiberwise_of_maps_to (fun x (_ : x ∈ univ) => mem_univ (f x))]
  apply sum_congr rfl
  intro i _
  by_cases h : P i
  · rw [if_pos h]
    conv_rhs => rw [← sum_filter]
    apply sum_congr rfl
    intro x hx
    simp [(mem_filter.mp hx).2,h]
  · rw [if_neg h]
    apply sum_eq_zero
    intro x hx
    simp [(mem_filter.mp hx).2,h]

theorem uniform_layer_type (J : Fin D → Ω → Bool)
    {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (h : ∀ j, weight (fun x => J j x = true) = (Fintype.card Ω:ℝ)*q)
    (Y : ℕ) (hY : Y ≤ D) :
    weight (fun x : Fin D → Ω => (univ.filter (fun j => J j (x j))).card = Y) ≤
      (Fintype.card (Fin D → Ω):ℝ)*Real.exp (-(D*binaryKL ((Y:ℝ)/D) q)) := by
  let P (b : Fin D → Bool) := (univ.filter fun j => b j).card = Y
  rw [weight_mapping (fun (x : Fin D → Ω) j => J j (x j)) P]
  simp_rw [layer_law J (fun _ => q) h]
  have hs := sign_type_le (univ : Finset (Fin D)) (fun _ => q)
    (fun _ => Set.Ioo_subset_Icc_self hq) hq (fun _ _ => rfl) Y (by simpa)
  rw [card_univ,Fintype.card_fin] at hs
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ Fintype.card (Fin D → Ω)))
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  unfold P
  split_ifs <;> simp

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``weight_pi, ``layer_law, ``uniform_layer_type] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
