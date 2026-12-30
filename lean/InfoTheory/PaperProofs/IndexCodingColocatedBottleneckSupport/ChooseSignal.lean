import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Confusion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
variable {X A B : Type} [Fintype A] [Fintype B] [Nonempty B]

/-- For each message value choose a signal of greatest remaining weight. -/
theorem choose_signal (S : Finset X) (a : X → A) (f : X → B)
    (family : A → Finset B) (hf : ∀ x ∈ S, f x ∈ family (a x)) (w : X → ℝ) :
    ∃ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, a x = a y → f x = f y) ∧
      (∑ x ∈ S, w x / (family (a x)).card) ≤ ∑ x ∈ T, w x := by
  let cell (i : A) := S.filter fun x => a x = i
  let score (i : A) (b : B) := ∑ x ∈ (cell i).filter (fun x => f x = b), w x
  choose g _ hg using fun i => exists_max_image (univ : Finset B) (score i) univ_nonempty
  let T := S.filter fun x => f x = g (a x)
  refine ⟨T,filter_subset _ _,?_,?_⟩
  · intro x hx y hy he
    exact (mem_filter.mp hx).2.trans ((congrArg g he).trans (mem_filter.mp hy).2.symm)
  rw [← sum_fiberwise_of_maps_to (s := S) (g := a) (fun _ _ => mem_univ _),
      ← sum_fiberwise_of_maps_to (s := T) (g := a) (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro i _
  have ht : T.filter (fun x => a x = i) = (cell i).filter (fun x => f x = g i) := by
    ext x
    simp only [T,cell,mem_filter]
    constructor
    · rintro ⟨⟨h,e⟩,r⟩
      exact ⟨⟨h,r⟩,r ▸ e⟩
    rintro ⟨⟨h,r⟩,e⟩
    exact ⟨⟨h,by rw [r,e]⟩,r⟩
  rw [ht]
  change (∑ x ∈ cell i, w x / (family (a x)).card) ≤ score i (g i)
  by_cases hc : (cell i).Nonempty
  · obtain ⟨x,hx⟩ := hc
    have hm : ∀ y ∈ cell i, f y ∈ family i := by
      intro y hy
      obtain ⟨h,e⟩ := mem_filter.mp hy
      exact e ▸ hf y h
    have hn : 0 < (family i).card := card_pos.mpr ⟨_,hm x hx⟩
    calc
      _ = (∑ y ∈ cell i, w y) / (family i).card := by
        rw [sum_div]
        exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < (family i).card)]
        rw [← sum_fiberwise_of_maps_to (g := f) hm]
        exact (sum_le_sum (fun b hb => hg i b (mem_univ _)) :
          (∑ b ∈ family i, score i b) ≤ ∑ _b ∈ family i, score i (g i)).trans_eq
            (by simp [mul_comm])
  simp [score,not_nonempty_iff_eq_empty.mp hc]

open Lean in
run_cmd do
  for n in #[``choose_signal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
