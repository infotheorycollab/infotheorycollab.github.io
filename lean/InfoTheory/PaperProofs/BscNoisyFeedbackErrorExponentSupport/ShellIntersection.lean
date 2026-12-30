import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WordOverlap

/-! Exact sizes of intersections of equal-radius binary spheres. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
namespace Spectrum
variable {n r : ℕ}

def positions (x y : Word n) := Finset.univ.filter fun k => x k ≠ y k

def commonOutputs (x z : Word n) (r : ℕ) :=
  Finset.univ.filter fun y => wordDistance x y = r ∧ wordDistance z y = r

def commonCount (n r d : ℕ) :=
  if d % 2 = 0 ∧ d/2 ≤ r then d.choose (d/2) * (n-d).choose (r-d/2) else 0

theorem positions_card (x y : Word n) : (positions x y).card = wordDistance x y := by
  simp [positions,wordDistance,Finset.card_filter]

theorem distance_parts (x z y : Word n) :
    let A := positions x y
    let D := positions x z
    wordDistance x y = (A ∩ D).card + (A \ D).card ∧
    wordDistance z y = D.card - (A ∩ D).card + (A \ D).card := by
  intro A D
  have he : positions z y = (D \ A) ∪ (A \ D) := by
    ext k
    cases hx : x k <;> cases hz : z k <;> cases hy : y k <;> simp [A,D,positions,hx,hz,hy]
  have hd : Disjoint (D \ A) (A \ D) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk').1
  rw [← positions_card,← positions_card z,he,Finset.card_union_of_disjoint hd,Finset.card_sdiff (t:=D) (s:=A)]
  exact ⟨(Finset.card_inter_add_card_sdiff A D).symm,rfl⟩

theorem common_test (x z y : Word n) (r : ℕ) :
    let A := positions x y
    let D := positions x z
    y ∈ commonOutputs x z r ↔ (D.card % 2 = 0 ∧ D.card/2 ≤ r) ∧
      (A ∩ D).card = D.card/2 ∧ (A \ D).card = r-D.card/2 := by
  intro A D
  have h : (A ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
  have hx : wordDistance x y = (A ∩ D).card + (A \ D).card := (distance_parts x z y).1
  have hz : wordDistance z y = D.card - (A ∩ D).card + (A \ D).card := (distance_parts x z y).2
  simp only [commonOutputs,Finset.mem_filter,Finset.mem_univ,true_and,hx,hz]
  omega

theorem common_count (x z : Word n) (r : ℕ) :
    (commonOutputs x z r).card = commonCount n r (wordDistance x z) := by
  let D := positions x z
  rw [← positions_card]
  change _ = commonCount n r D.card
  unfold commonCount
  split
  · rename_i hd
    let U := D.powersetCard (D.card/2)
    let V := Dᶜ.powersetCard (r-D.card/2)
    have ht : (U ×ˢ V).card = D.card.choose (D.card/2) * (n-D.card).choose (r-D.card/2) := by
      simp [U,V,Finset.card_product,Finset.card_powersetCard,Finset.card_compl]
    refine Eq.trans ?_ ht
    apply Finset.card_bij (fun y _ => (positions x y ∩ D,positions x y \ D))
    · intro y hy
      obtain ⟨_,ha,hb⟩ := (common_test x z y r).mp hy
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,ha⟩,
        Finset.mem_powersetCard.mpr ⟨?_,hb⟩⟩
      exact fun _ hk => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hk).2
    · intro y _ y' _ he
      have hf : positions x y = positions x y' := by
        have h := congrArg (fun a : Finset (Fin n) × Finset (Fin n) => a.1 ∪ a.2) he
        have hpart (s : Finset (Fin n)) : s ∩ D ∪ s \ D = s := by
          ext k
          simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
          tauto
        simpa only [hpart] using h
      funext k
      have h : k ∈ positions x y ↔ k ∈ positions x y' := by rw [hf]
      cases hx : x k <;> cases hy : y k <;> cases hy' : y' k <;>
        simp [positions,hx,hy,hy'] at h ⊢
    · rintro ⟨u,v⟩ huv
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
      obtain ⟨hu',ha⟩ := Finset.mem_powersetCard.mp hu
      obtain ⟨hv',hb⟩ := Finset.mem_powersetCard.mp hv
      let y := fun k => if k ∈ u ∪ v then !(x k) else x k
      have he : positions x y = u ∪ v := by
        ext k
        by_cases h : k ∈ u ∪ v <;> simp [positions,y,h] <;> grind
      have hu'' : positions x y ∩ D = u := by
        rw [he]
        ext k
        have h₁ : k ∈ u → k ∈ D := fun h => hu' h
        have h₂ : k ∈ v → k ∉ D := fun h => Finset.mem_compl.mp (hv' h)
        simp only [Finset.mem_inter,Finset.mem_union]
        tauto
      have hv'' : positions x y \ D = v := by
        rw [he]
        ext k
        have h₁ : k ∈ u → k ∈ D := fun h => hu' h
        have h₂ : k ∈ v → k ∉ D := fun h => Finset.mem_compl.mp (hv' h)
        simp only [Finset.mem_sdiff,Finset.mem_union]
        tauto
      exact ⟨y,(common_test x z y r).mpr ⟨hd,congrArg Finset.card hu'' |>.trans ha,
        congrArg Finset.card hv'' |>.trans hb⟩,Prod.ext hu'' hv''⟩
  · rename_i hd
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun y hy => hd ((common_test x z y r).mp hy).1
end Spectrum
open Lean Elab Command Spectrum in
run_cmd do
  for result in #[``positions_card,``distance_parts,``common_test,``common_count] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
