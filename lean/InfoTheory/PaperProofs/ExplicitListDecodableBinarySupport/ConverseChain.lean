import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseLists

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {Ω α β γ : Type} [Fintype Ω] [Nonempty Ω]

lemma z_congr {u : Ω → α} {v : Ω → β} (X : Ω → γ)
    (h : ∀ x w, u x = u w ↔ v x = v w) : z u X = z v X := by
  funext w
  have he := size_eq w (fun x => h x w)
  have he' : size (pair u X) w = size (pair v X) w :=
    size_eq w (fun x => by simp [pair,h])
  rw [z,z,he,he']

lemma z_triv (X : Ω → β) (w : Ω) :
    z trivObs X w = log (Fintype.card Ω) - log (size X w) := by
  have he : size (pair trivObs X) w = size X w :=
    size_eq w (fun _ => by simp [pair,trivObs])
  rw [z,he]
  simp [size,cell,trivObs]

lemma z_chain_le (u : Ω → α) (X : Ω → β) (Y : Ω → γ) (w : Ω) :
    z u X w ≤ z u Y w + z (pair u Y) X w := by
  rw [← z_pair]
  have h : size (pair u (pair Y X)) w ≤ size (pair u X) w :=
    size_le w (fun x e => by simp [pair] at e ⊢; exact ⟨e.1,e.2.2⟩)
  exact sub_le_sub_left (log_le_log (size_pos _ _) h) _

lemma chain_le (u : Ω → α) (X : Ω → β) (Y : Ω → γ) :
    av (z u X) ≤ av (z u Y) + av (z (pair u Y) X) := by
  rw [← av_add]
  exact av_mono (z_chain_le _ _ _)

lemma pair_le [Fintype γ] (u : Ω → α) (X : Ω → β) (Y : Ω → γ) :
    av (z u (pair X Y)) ≤ av (z u X) + av (z u Y) := by
  have e : z u (pair X Y) = fun w => z u X w + z (pair u X) Y w := funext (z_pair _ _ _)
  rw [e,av_add]
  exact add_le_add_right (condition_reduces u (pair u X) Y
    (fun _ _ h => congrArg Prod.fst h)) _

lemma vector_le {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
    (u : Ω → α) (X : Ω → ∀ i, B i) :
    av (z u X) ≤ ∑ i, av (z u (fun w => X w i)) := by
  let M := fun w i => mass u (fun x => X x i) w
  let q := fun w (x : ∀ i, B i) => ∏ i, M w i (x i)
  have hq (w : Ω) : ∑ x, q w x ≤ 1 := by
    unfold q
    rw [← Fintype.prod_sum (M w)]
    simp [M,mass_total]
  have hc (x w : Ω) (h : u x = u w) : q x = q w := by
    funext b
    exact Finset.prod_congr rfl (fun i _ => congrFun (mass_const u (fun x => X x i) h) _)
  have hh := ratio_bound u X q hc
    (fun w x => Finset.prod_nonneg (fun i _ => mass_nonneg _ _ _ _)) hq
  have he (w : Ω) : q w (X w) = exp (-(∑ i, z u (fun x => X x i) w)) := by
    unfold q M
    rw [← Finset.sum_neg_distrib,exp_sum]
    exact Finset.prod_congr rfl (fun i _ => mass_real _ _ _)
  simp_rw [he,← exp_add,← sub_eq_add_neg] at hh
  have hl := (av_mono (fun w => add_one_le_exp
    (z u X w - (∑ i, z u (fun x => X x i) w)))).trans hh
  rw [av_add,av_const,av_sub,av_sum] at hl
  linarith


open Lean in
run_cmd do
  for n in #[``z_congr, ``z_triv, ``z_chain_le, ``chain_le, ``pair_le, ``vector_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
