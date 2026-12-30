import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.EmbedSpec
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.BetaFromHCG
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ConeDistComp
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LowerCut
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Pippenger
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open Render UpperCut
namespace FiveWay

/-- Chan–Grant (2014, Thm. 3.1(2)) zero-error equals vanishing-error capacity
on co-located-source unit-edge DAGs with a non-local demand. -/
def ColocatedZeroEq : Prop :=
  ∀ g, Render.admissible g →
    dagZeroErrorCapacity (CertRec.net g) = dagAsympCapacity (CertRec.net g)

/-- Direction (a) → (b) of Theorem 4: uniform computability of $\beta(G)$
implies uniform Hausdorff computability of bounded almost-entropic cones. -/
theorem hcg_of_uniform
    (hT : ∀ n, 2 ≤ n → TightPreservation n)
    (hden : ∀ n, 0 < n → InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n)
    (hu : Render.uniform) : Radial.HCG := by
  apply Radial.equivalent.1.mpr
  have habove := UpperCut.rate_above hu
  have hre : REPred (fun v : RationalEntropyCode => ((Embed.embed v).2 : ℝ) < rate (Embed.embed v).1) :=
    re_preimage habove Embed.prim_embed.to_comp
  obtain ⟨u, hu_comp, hu_iff⟩ := re_iff_stage.mp hre
  let step : RationalEntropyCode → ℕ → Bool := fun v k =>
    decide (¬ Algorithm.valid v) || (decide (CertGadget.promise v) && u v k)
  have hstep : Computable₂ step :=
    Primrec.or.to_comp.comp
      (Algorithm.prim_valid.not.computablePred.decide.comp Computable.fst)
      (Primrec.and.to_comp.comp
        (CertGadget.prim_promise.computablePred.decide.comp Computable.fst) hu_comp)
  apply re_iff_stage.mpr
  refine ⟨step, hstep, fun v => ?_⟩
  have hcrit : ¬ AMEM v ↔ ¬ Algorithm.valid v ∨
      CertGadget.promise v ∧ ((Embed.embed v).2 : ℝ) < rate (Embed.embed v).1 := by
    constructor
    · intro hn
      by_cases hv : Algorithm.valid v
      · have ht : 2 ≤ v.1.arity := Classical.byContradiction fun hs => hn (Algorithm.small_valid v hv hs)
        have hp : CertGadget.promise v := ⟨ht, by rw [CertGadget.real_q]; exact hv⟩
        obtain ⟨_, hle, heq, _, _⟩ := Embed.embed_spec hp (hT _ ht) (hden _ (by omega))
        refine .inr ⟨hp, lt_of_le_of_ne hle ?_⟩
        intro hEq
        exact hn (heq.mp hEq.symm)
      · exact .inl hv
    · rintro (hv | ⟨hp, hlt⟩)
      · exact fun hx => hv (Known.almostEntropic_isPolymatroid ((AMEM_iff_numerator v).mp hx))
      · obtain ⟨_, _, heq, _, _⟩ := Embed.embed_spec hp (hT _ hp.1) (hden _ (lt_of_lt_of_le (by decide) hp.1))
        intro hx
        have hEq : rate (Embed.embed v).1 = ((Embed.embed v).2 : ℝ) := heq.mpr hx
        linarith
  rw [hcrit]
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (hv | ⟨hp, hlt⟩)
    · exact ⟨0, .inl hv⟩
    · obtain ⟨k, hk⟩ := (hu_iff v).mp hlt
      exact ⟨k, .inr ⟨hp, hk⟩⟩
  · rintro ⟨k, hv | ⟨hp, hk⟩⟩
    · exact .inl hv
    · exact .inr ⟨hp, (hu_iff v).mpr ⟨k, hk⟩⟩

/-- The four-way equivalence (a) ↔ (b) ↔ (c) ↔ (d) of Theorem 4,
independent of Chan–Grant's co-located region theorem. -/
theorem four_way
    (hT : ∀ n, 2 ≤ n → TightPreservation n)
    (hden : ∀ n, 0 < n → InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n) :
    (Render.uniform ↔ Radial.HCG) ∧
    (Radial.HCG ↔ ConeDistComp.UniformConeDist) ∧
    (Radial.HCG ↔ REPred SIIP) :=
  ⟨⟨hcg_of_uniform hT hden, BetaFromHCG.uniform_of_hcg hden⟩,
   ConeDistComp.hcg_iff_coneDist,
   Radial.equivalent.2⟩

/-- Full five-way equivalence of Theorem 4: (a) uniform computability of $\beta(G)$,
(b) uniform Hausdorff computability of bounded almost-entropic cones $K_{n,B}$,
(c) uniform computability of $d_\infty(h, \overline{\Gamma^*_n})$,
(d) $\mathsf{SIIP} \in \Sigma_1^0$, and
(e) uniform computability of $C_{\mathrm{asymp}}(\mathcal{N})$ (equivalently $C_0(\mathcal{N})$)
on finite unit-edge co-located-source DAGs with a non-local demand. -/
theorem five_way
    (hT : ∀ n, 2 ≤ n → TightPreservation n)
    (hden : ∀ n, 0 < n → InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n)
    (hcol : Render.ColocatedRegion)
    (hzero : ColocatedZeroEq) :
    (Render.uniform ↔ Radial.HCG) ∧
    (Radial.HCG ↔ ConeDistComp.UniformConeDist) ∧
    (Radial.HCG ↔ REPred SIIP) ∧
    (Radial.HCG ↔ Render.promised false) ∧
    (Render.promised false ↔ Render.promised true) := by
  obtain ⟨hab, hbc, hbd⟩ := four_way hT hden
  have hbe : Radial.HCG ↔ Render.promised false :=
    ⟨Render.from_nets hcol, fun hp => hab.mp (Render.from_promise false hp)⟩
  have hzz : Render.promised false ↔ Render.promised true := by
    have hcost (g : CertRec.Graph) (hg : Render.admissible g) :
        Render.cost true g = Render.cost false g := by
      simp only [Render.cost, ↓reduceIte, Bool.false_eq_true]
      exact hzero g hg
    constructor
    · rintro ⟨Y, N, hY, hN, hspec⟩
      refine ⟨Y, N, hY, hN, fun g hg p q k => ?_⟩
      rw [hcost g hg]
      exact hspec g hg p q k
    · rintro ⟨Y, N, hY, hN, hspec⟩
      refine ⟨Y, N, hY, hN, fun g hg p q k => ?_⟩
      rw [← hcost g hg]
      exact hspec g hg p q k
  exact ⟨hab, hbc, hbd, hbe, hzz⟩

/-- Corollary 2 (Pippenger's problem implies computability of $\beta(G)$):
decidability of weak unconditional linear information inequalities implies
uniform computability of $\beta(G)$, without invoking `ColocatedRegion`. -/
theorem pippenger_implies_beta
    (hden : ∀ n, 0 < n → InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n)
    (h : ComputablePred IIP) : Render.uniform :=
  BetaFromHCG.uniform_of_hcg hden (Radial.equivalent.2.mpr (strict_re_of_weak_computable h))

end FiveWay

open Lean in
run_cmd do
  for n in #[``FiveWay.ColocatedZeroEq, ``FiveWay.hcg_of_uniform, ``FiveWay.four_way,
      ``FiveWay.five_way, ``FiveWay.pippenger_implies_beta] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
