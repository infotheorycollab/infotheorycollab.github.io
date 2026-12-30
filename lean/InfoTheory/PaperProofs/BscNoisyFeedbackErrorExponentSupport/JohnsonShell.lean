import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonIncidence

/-! Integer distance spheres on the constant-weight slice. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
open Finset
variable {n w r : ℕ}

def shell (x : Slice n w) (r : ℕ) := (univ : Finset (Slice n w)).filter
  (fun y => (x.val ∩ y.val).card = w-r)

theorem shell_card (x : Slice n w) (hr : r ≤ w) :
    (shell x r).card = w.choose r*(n-w).choose r := by
  let U := x.val.powersetCard (w-r)
  let V := x.valᶜ.powersetCard r
  have he : (U ×ˢ V).card = w.choose r*(n-w).choose r := by
    simp [U,V,card_word,Finset.card_compl,Nat.choose_symm hr]
  refine Eq.trans ?_ he
  apply Finset.card_bij (fun y _ => (x.val ∩ y.val,y.val \ x.val))
  · intro y hy
    have hh := (mem_filter.mp hy).2
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,hh⟩,
      mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,?_⟩⟩
    have h := card_inter_add_card_sdiff y.val x.val
    rw [inter_comm,hh,card_word] at h
    dsimp only; omega
  · intro y _ z _ h
    have ht := congrArg (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2) h
    have hu (s : Finset (Fin n)) : x.val ∩ s ∪ s \ x.val = s := by
      ext a
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    exact Subtype.ext (by simpa only [hu] using ht)
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨hu',ha⟩ := mem_powersetCard.mp hu
    obtain ⟨hv',hb⟩ := mem_powersetCard.mp hv
    have hdis : Disjoint u v := disjoint_left.mpr fun _ h h' => (mem_compl.mp (hv' h')) (hu' h)
    have h₁ : x.val ∩ (u ∪ v) = u := by
      ext a
      have h : a ∈ u → a ∈ x.val := fun h => hu' h
      have h' : a ∈ v → a ∉ x.val := fun h => mem_compl.mp (hv' h)
      simp only [mem_inter,mem_union]
      tauto
    have h₂ : (u ∪ v) \ x.val = v := by
      ext a
      have h : a ∈ u → a ∈ x.val := fun h => hu' h
      have h' : a ∈ v → a ∉ x.val := fun h => mem_compl.mp (hv' h)
      simp only [mem_sdiff,mem_union]
      tauto
    let y : Slice n w := ⟨u ∪ v, mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_union_of_disjoint hdis,ha,hb,Nat.sub_add_cancel hr]⟩⟩
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,(congrArg Finset.card h₁).trans ha⟩,Prod.ext h₁ h₂⟩

end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
open Lean Elab Command InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson in
run_cmd do
  for ax in ← Lean.collectAxioms ``shell_card do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "shell_card depends on {ax}"
