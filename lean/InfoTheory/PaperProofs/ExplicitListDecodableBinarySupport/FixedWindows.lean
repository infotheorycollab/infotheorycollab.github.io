import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedCount
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedBinaryVolume
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedSpectrum

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {m N : ℕ}

def centers (g : Fin N → Finset (BitVector m)) (J : Finset (Fin N)) :=
  Fintype.piFinset (fun i => if i ∈ J then Finset.univ else g i)

lemma center_card {g : Fin N → Finset (BitVector m)} {q : ℕ} (hg : ∀ i, (g i).card ≤ q)
    (J : Finset (Fin N)) :
    (centers g J).card ≤ (2^m)^J.card * q^(N-J.card) := by
  unfold centers
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ i, if i ∈ J then 2^m else q := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro i _
      split
      · simp [binary_card]
      · exact hg i
    _ = _ := by
      have h₁ : (Finset.univ.filter (fun i => i ∈ J)) = J := by ext; simp
      have h₂ : (Finset.univ.filter (fun i => i ∉ J)) = Finset.univ \ J := by ext; simp
      rw [Finset.prod_ite,h₁,h₂,Finset.prod_const,Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]

def perturb (J : Finset (Fin N)) (x : Fin N → BitVector m)
    (a : J × Fin m → ZMod 2) (i : Fin N) : BitVector m :=
  if hi : i ∈ J then x i - (fun k => a (⟨i,hi⟩,k)) else x i

lemma perturb_inj (J : Finset (Fin N)) (x : Fin N → BitVector m) :
    Function.Injective (perturb J x) := by
  intro a b h
  funext z
  rcases z with ⟨i,k⟩
  have he := congrFun h i.1
  simp only [perturb,dif_pos i.2,sub_right_inj] at he
  exact congrFun he k

lemma perturb_dist (J : Finset (Fin N)) (x : Fin N → BitVector m)
    (a : J × Fin m → ZMod 2) :
    distance x (perturb J x a) = cost bit a := by
  let f (i : Fin N) := (bitWeight (x i - perturb J x a i):ℝ)
  have hs : ∑ i ∈ J, f i = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [f,perturb,hi,bitWeight_zero]
  change ∑ i, f i = _
  rw [← hs,← J.sum_attach,Finset.attach_eq_univ,cost,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [f,perturb,i.2,bitWeight,bit]

lemma perturb_center {g : Fin N → Finset (BitVector m)}
    (J : Finset (Fin N)) {x : Fin N → BitVector m} (hx : ∀ i, x i ∈ g i)
    (a : J × Fin m → ZMod 2) : perturb J x a ∈ centers g J := by
  rw [centers,Fintype.mem_piFinset]
  intro i
  by_cases hi : i ∈ J
  · simp [hi]
  · simpa [hi,perturb] using hx i


open Lean in
run_cmd do
  for n in #[``center_card, ``perturb_inj, ``perturb_dist, ``perturb_center] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
