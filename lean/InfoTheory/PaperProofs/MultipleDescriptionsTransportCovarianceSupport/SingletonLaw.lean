import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Relaxation

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.MultipleDescriptionsGeneral
open InfoTheory.Problems.MultiterminalSourceCoding

abbrev BitLaw := ProbDist (Bool × Bool × Bool)
def pack (x : Bool × Bool × Bool) : TripleBlock 1 :=
  ((fun _ => x.1), (fun _ => x.2.1), (fun _ => x.2.2))
def unpack (x : TripleBlock 1) := (x.1 0,x.2.1 0,x.2.2 0)

theorem pack_all (J : ProbDist (TripleBlock 1)) : (J.map unpack).map pack = J := by
  have he : pack ∘ unpack = id := by
    funext x
    apply Prod.ext
    · funext i
      exact congrArg x.1 (Subsingleton.elim (0 : Fin 1) i)
    · apply Prod.ext
      · funext i; exact congrArg x.2.1 (Subsingleton.elim (0 : Fin 1) i)
      · funext i; exact congrArg x.2.2 (Subsingleton.elim (0 : Fin 1) i)
  rw [map_comp_eq,he,map_id_eq]

theorem pack_fair (P : BitLaw) :
    (P.map pack).fst = iidDist fair 1 ↔ P.fst.pmf true = 1/2 := by
  let f : Bool → Word 1 := fun b _ => b
  have he : (P.map pack).fst = P.fst.map f := by
    rw [← map_fst_eq_fst,← map_fst_eq_fst P,map_comp_eq,map_comp_eq]
    rfl
  have h₁ : (P.fst.map f).map (fun w => w 0) = P.fst := by
    rw [map_comp_eq]
    exact map_id_eq _
  rw [he]
  constructor
  · intro h
    rw [h,iid_coord_law] at h₁
    rw [← h₁,fair_pmf]
  · intro h
    have hp : P.fst = fair := by
      apply probDist_eq_of_pmf
      intro b
      have hs := P.fst.sum_one
      rw [Fintype.sum_bool] at hs
      rw [fair_pmf]
      cases b <;> linarith
    have hf : f ∘ (fun w : Word 1 => w 0) = id := by
      funext w i
      exact congrArg w (Subsingleton.elim (0:Fin 1) i)
    rw [hp,← iid_coord_law fair (0:Fin 1),map_comp_eq,hf,map_id_eq,iid_coord_law]

theorem pack_info (P : BitLaw) : mutualInfo (P.map pack).snd = mutualInfo P.snd := by
  let f : Bool → Word 1 := fun b _ => b
  have hi : Function.Injective f := fun _ _ h => congrFun h 0
  have he : (P.map pack).snd = P.snd.map (Prod.map f f) := by
    rw [← map_snd_eq_snd,← map_snd_eq_snd P,map_comp_eq,map_comp_eq]
    rfl
  rw [he]
  have h₁ : (P.snd.map (Prod.map f f)).fst = P.snd.fst.map f := by
    rw [← map_fst_eq_fst,← map_fst_eq_fst P.snd,map_comp_eq,map_comp_eq]
    rfl
  have h₂ : (P.snd.map (Prod.map f f)).snd = P.snd.snd.map f := by
    rw [← map_snd_eq_snd,← map_snd_eq_snd P.snd,map_comp_eq,map_comp_eq]
    rfl
  unfold mutualInfo
  rw [h₁,h₂,shannonEntropy_map_of_injective _ hi,shannonEntropy_map_of_injective _ hi,
    shannonEntropy_map_of_injective _ (hi.prodMap hi)]

theorem pack_cost (P : BitLaw) :
    blockCost (P.map pack) =
      (P.pmf (false,true,false) + P.pmf (false,true,true) +
       P.pmf (true,false,false) + P.pmf (true,false,true)) +
      (P.pmf (false,false,true) + P.pmf (false,true,true) +
       P.pmf (true,false,false) + P.pmf (true,true,false)) := by
  unfold blockCost
  rw [← sum_pmf_mul_comp P pack (fun x =>
    blockDist binHamming x.1 x.2.1 + blockDist binHamming x.1 x.2.2)]
  simp [pack,Fintype.sum_prod_type,Fintype.sum_bool,blockDist,binHamming]
  <;> ring

run_cmd do
  for result in [``BitLaw,``pack,``unpack,``pack_all,``pack_fair,``pack_info,``pack_cost] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
