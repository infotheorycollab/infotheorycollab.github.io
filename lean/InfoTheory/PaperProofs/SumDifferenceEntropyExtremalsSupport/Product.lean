import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Signs
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

variable {H : Type} [AddCommGroup H]

omit [AddCommGroup G] [AddCommGroup H] in
theorem prod_entropy {P : GroupPMF G} {Q : GroupPMF H}
    (hP : P.HasFiniteEntropy) (hQ : Q.HasFiniteEntropy) :
    (P.prod Q).HasFiniteEntropy ∧ (P.prod Q).entropy = P.entropy + Q.entropy := by
  have he (p : G × H) : entTerm ((P.prod Q).pmf p) =
      entTerm (P.pmf p.1) * Q.pmf p.2 + P.pmf p.1 * entTerm (Q.pmf p.2) := by
    rw [show (P.prod Q).pmf p = P.pmf p.1 * Q.pmf p.2 from rfl, ent_mul (P.nonneg p.1) (Q.nonneg p.2)]
    ring
  have hs : Summable (fun p : G × H => entTerm (P.pmf p.1) * Q.pmf p.2) :=
    hP.mul_of_nonneg Q.summable (fun a => entTerm_nonneg (P.nonneg a) (P.le_one a)) Q.nonneg
  have ht : Summable (fun p : G × H => P.pmf p.1 * entTerm (Q.pmf p.2)) :=
    P.summable.mul_of_nonneg hQ P.nonneg (fun b => entTerm_nonneg (Q.nonneg b) (Q.le_one b))
  refine ⟨(hs.add ht).congr (fun p => (he p).symm), ?_⟩
  unfold entropy
  simp_rw [he]
  rw [hs.tsum_add ht, (tsum_mul_tsum_of_summable_norm hP.norm Q.summable.norm).symm,
      (tsum_mul_tsum_of_summable_norm P.summable.norm hQ.norm).symm,
      Q.tsum_one, P.tsum_one, mul_one, one_mul]

theorem prod_conv (P R : GroupPMF G) (Q S : GroupPMF H) :
    (P.prod Q).conv (R.prod S) = (P.conv R).prod (Q.conv S) := by
  apply GroupPMF.ext
  rintro ⟨x,y⟩
  have s {A : Type} [AddCommGroup A] (U V : GroupPMF A) (z : A) :
      Summable (fun a => U.pmf a * V.pmf (z-a)) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (U.nonneg _) (V.nonneg _))
      (fun a => mul_le_of_le_one_right (U.nonneg _) (V.le_one _)) U.summable
  simp only [prod,conv_pmf_eq,Prod.fst_sub,Prod.snd_sub]
  rw [tsum_mul_tsum_of_summable_norm (s P R x).norm (s Q S y).norm]
  apply tsum_congr
  intro p
  ring

theorem reflect_prod (P : GroupPMF G) (Q : GroupPMF H) :
    reflect (P.prod Q) = (reflect P).prod (reflect Q) := rfl

open Lean in
run_cmd do
  for n in #[``prod_entropy, ``prod_conv, ``reflect_prod] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
