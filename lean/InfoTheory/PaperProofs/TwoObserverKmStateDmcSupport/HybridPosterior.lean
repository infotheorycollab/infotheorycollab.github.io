import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HybridRegion
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Encode

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer Known.Operational
namespace Hybrid
variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]

lemma product_of_given (P : ProbDist Ω) (x : Ω → A) (y : Ω → B)
    (h : given P x y = H P x) : P.map (pair x y) = (P.map x).prod (P.map y) := by
  have hx : (P.map (pair x y)).fst = P.map x := by
    rw [← map_fst_eq_fst,map_comp_eq]
    rfl
  have hy : (P.map (pair x y)).snd = P.map y := by
    rw [← map_snd_eq_snd,map_comp_eq]
    rfl
  have hi : mutualInfo (P.map (pair x y)) = 0 := by
    rw [mutualInfo,hx,hy]
    change info P x y = 0
    rw [info_eq,h,sub_self]
  rw [← hx,← hy]
  exact (mutualInfo_eq_zero_iff_indep _).mp hi

lemma slices (P : ProbDist Ω) (z s : Ω → Bool) (y : Ω → A)
    (h : given P z (pair s y) = H P z) (c : A) (hc : 0 < (P.map y).pmf c) :
    (slice P y c).map (pair z s) =
      (P.map z).prod ((slice P y c).map s) := by
  apply probDist_eq_of_pmf
  rintro ⟨i,j⟩
  apply mul_left_cancel₀ hc.ne'
  rw [← slice_map]
  have he : (P.map (pair (pair z s) y)).pmf ((i,j),c) =
      (P.map (pair z (pair s y))).pmf (i,j,c) := by
    simp only [ProbDist.map,pair,Prod.mk.injEq,and_assoc]
  rw [he,product_of_given P z _ h]
  change (P.map z).pmf i * (P.map (pair s y)).pmf (j,c) = _
  rw [slice_map]
  simp only [ProbDist.prod]
  ring

lemma complement (D : ProbDist Bool) : D.pmf false = 1-D.pmf true := by
  have h := D.sum_one
  rw [Fintype.sum_bool] at h
  linarith

lemma bern_entropy (P : ProbDist Ω) (z : Ω → Bool) :
    H P z = binaryEntropy ((P.map z).pmf true) := by
  rw [H,shannonEntropy,Fintype.sum_bool,complement]
  rfl

lemma xor_entropy (P : ProbDist Ω) (z s : Ω → Bool) (y : Ω → A)
    (h : given P z (pair s y) = H P z) (c : A) (hc : 0 < (P.map y).pmf c) :
    H (slice P y c) (fun i => s i ^^ z i) =
      mglFun ((P.map z).pmf true) (H (slice P y c) s) := by
  refine conditional_bsc P s _ _ _ ?_ c hc
  intro b hb
  let f := fun q : Bool × Bool => q.2 ^^ q.1
  change ((slice P y b).map (f ∘ pair z s)).pmf true = _
  rw [← map_comp_eq,slices P z s y h b hb]
  have he (R S : ProbDist Bool) :
      ((R.prod S).map f).pmf true = binaryConv (S.pmf true) (R.pmf true) := by
    simp [ProbDist.map,ProbDist.prod,Fintype.sum_prod_type,Fintype.sum_bool,f,complement,binaryConv]
    ring
  exact he _ _
end Hybrid

open Lean in
run_cmd do
  for n in #[``Hybrid.product_of_given, ``Hybrid.slices, ``Hybrid.xor_entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
