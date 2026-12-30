import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenWindow

/-! Keeping or forgetting the finite mixing variable in a prediction
problem. Entropies in this file are in bits. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]

def tagged (P : ProbDist X) (Q : X → ProbDist U) :=
  (DMC.mk (fun x y => (Q x).pmf y) (fun x y => (Q x).nonneg y)
    (fun x => (Q x).sum_one)).joint P

lemma tagged_entropy (P : ProbDist X) (Q : X → ProbDist U) :
    shannonEntropy (tagged P Q) = shannonEntropy P + av P (fun x => shannonEntropy (Q x)) := by
  unfold tagged
  rw [dmc_joint_shannonEntropy]
  rfl

def indexed (P : ProbDist X) (Q : X → ProbDist (Bool × U)) :=
  (tagged P Q).map (fun z => (z.2.1,z.1,z.2.2))

lemma indexed_av (P : ProbDist X) (Q : X → ProbDist (Bool × U))
    (f : Bool × X × U → ℝ) :
    av (indexed P Q) f = av P (fun x => av (Q x) (fun z => f (z.1,x,z.2))) := by
  unfold indexed av
  rw [← sum_pmf_mul_comp,Fintype.sum_prod_type]
  simp only [tagged,DMC.joint,mul_assoc,mul_sum]

lemma indexed_entropy (P : ProbDist X) (Q : X → ProbDist (Bool × U)) :
    condEntropy (indexed P Q) = av P (fun x => condEntropy (Q x)) := by
  have hs : (indexed P Q).snd = tagged P (fun x => (Q x).snd) := by
    apply av_ext
    intro f
    rw [← map_snd_eq_snd]
    have he : av ((indexed P Q).map Prod.snd) f =
        av (indexed P Q) (f ∘ Prod.snd) := (sum_pmf_mul_comp _ _ _).symm
    rw [he,indexed_av]
    unfold av tagged
    rw [Fintype.sum_prod_type]
    simp only [DMC.joint,Function.comp_apply,mul_sum,mul_assoc]
    apply sum_congr rfl
    intro x _
    rw [← map_snd_eq_snd]
    simp only [← mul_sum]
    rw [← sum_pmf_mul_comp]
  have ht : shannonEntropy (indexed P Q) = shannonEntropy (tagged P Q) := by
    apply shannonEntropy_map_of_injective
    rintro ⟨x,b,u⟩ ⟨y,c,v⟩ h
    simp at h
    exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
  unfold condEntropy
  rw [ht,hs,tagged_entropy,tagged_entropy,av_sub]
  ring

theorem condition_mix (P : ProbDist X) (Q : X → ProbDist (Bool × U)) :
    av P (fun x => condEntropy (Q x)) ≤ condEntropy (mixLaw P Q) := by
  have he : (indexed P Q).map (Prod.map id Prod.snd) = mixLaw P Q := by
    apply av_ext
    intro f
    have h : av ((indexed P Q).map (Prod.map id Prod.snd)) f =
        av (indexed P Q) (f ∘ Prod.map id Prod.snd) := (sum_pmf_mul_comp _ _ _).symm
    rw [h,indexed_av,av_mixLaw]
    rfl
  rw [← indexed_entropy,← he]
  exact condEntropy_le_map_right _ _

lemma condition_prepend (P : ProbDist X) (Q : ProbDist (Bool × U))
    (g : X × U → V) (hg : Function.Injective g) :
    condEntropy ((indexed P (fun _ => Q)).map (Prod.map id g)) = condEntropy Q := by
  rw [condEntropy,← map_snd_eq_snd,map_comp_eq]
  have he : Prod.snd ∘ Prod.map (id : Bool → Bool) g = g ∘ Prod.snd := rfl
  rw [he,← map_comp_eq,map_snd_eq_snd,
    shannonEntropy_map_of_injective _ (Function.injective_id.prodMap hg),
    shannonEntropy_map_of_injective _ hg]
  exact (indexed_entropy P (fun _ => Q)).trans (av_const P _)

end
run_cmd do
  for result in #[``tagged_entropy, ``indexed_av, ``indexed_entropy, ``condition_mix,
      ``condition_prepend] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
