import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.EmbedSpec
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.BetaFromHCG
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Obstruction
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SparsePair
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LowerCut
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.PromisedHard
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Problems.LinearInformationInequalityDecidability
open Render UpperCut
namespace AlgebraicObstruction

/-- Hypothesis (Y1) (Yashfe 2025, Thm. 1): exact membership of integer vectors
in the almost-entropic cone $\overline{\Gamma^*_n}$ is undecidable. -/
def YashfeY1 : Prop :=
  ¬ ComputablePred (fun c : IneqCode => InAlmostEntropicCone c.arity c.vector)

/-- An effective language of first-order formulas over $(\mathbb{R}, +, \cdot, <, 0, 1)$
equipped with Tarski's (1951) effective decision procedure on integer substitutions. -/
structure RealFormulaLanguage where
  Formula : Type
  [prim : Primcodable Formula]
  holds : Formula → ℝ → Prop
  decideInt : Formula → ℕ → Bool
  decideInt_comp : Computable₂ decideInt
  decideInt_iff : ∀ φ (k : ℕ), decideInt φ k = true ↔ holds φ (k : ℝ)

attribute [instance] RealFormulaLanguage.prim

/-- Non-vacuity witness for `RealFormulaLanguage`. -/
theorem realFormulaLanguage_nonempty : Nonempty RealFormulaLanguage :=
  ⟨{ Formula := ℕ
     holds := fun n x => x = (n : ℝ)
     decideInt := fun n k => decide (k = n)
     decideInt_comp := (Primrec.eq.decide.comp Primrec.snd Primrec.fst).to_comp
     decideInt_iff := fun n k => by simp [Nat.cast_inj] }⟩

/-- First-order infimum characterization of an optimization program (covering finite LPs,
SDPs, and polynomial programs with attained or unattained infima). -/
def isInfimum {α : Type} (feas : α → Prop) (obj : α → ℝ) (x : ℝ) : Prop :=
  (∀ z, feas z → x ≤ obj z) ∧ (∀ ε > 0, ∃ z, feas z ∧ obj z < x + ε)

theorem isInfimum_unique {α : Type} {feas : α → Prop} {obj : α → ℝ} {x y : ℝ}
    (hx : isInfimum feas obj x) (hy : isInfimum feas obj y) : x = y := by
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨z, hz, hzy⟩ := hy.2 ((x - y) / 2) (by linarith)
    have := hx.1 z hz
    linarith
  · by_contra! hlt
    obtain ⟨z, hz, hzx⟩ := hx.2 ((y - x) / 2) (by linarith)
    have := hy.1 z hz
    linarith

/-- Theorem 5(a), first part: under (Y1), no algorithm maps every loopless digraph $G$
to a first-order real formula uniquely defining $\beta(G)$. -/
theorem no_first_order_formula
    (hY1 : YashfeY1)
    (hT : ∀ n, 2 ≤ n → TightPreservation n)
    (hden : ∀ n, 0 < n → InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n)
    (L : RealFormulaLanguage) :
    ¬ ∃ φ : Digraph → L.Formula, Computable φ ∧
      ∀ G (x : ℝ), L.holds (φ G) x ↔ x = rate G := by
  rintro ⟨φ, hφ, hspec⟩
  apply hY1
  let toCode : IneqCode → RationalEntropyCode := fun c => (c, 0)
  have htoCode : Primrec toCode := Primrec.id.pair (Primrec.const 0)
  let dec : IneqCode → Bool := fun c =>
    decide (Algorithm.valid (toCode c)) &&
      (decide (c.arity < 2) || L.decideInt (φ (Embed.embed (toCode c)).1) (Embed.embed (toCode c)).2)
  have hdec : Computable dec := by
    have hv : Computable (fun c : IneqCode => decide (Algorithm.valid (toCode c))) :=
      (Algorithm.prim_valid.comp htoCode).decide.to_comp
    have hlt : Computable (fun c : IneqCode => decide (c.arity < 2)) :=
      (Primrec.nat_lt.comp IneqCode.prim_arity (Primrec.const 2)).decide.to_comp
    have hemb : Computable (fun c : IneqCode => Embed.embed (toCode c)) :=
      (Embed.prim_embed.comp htoCode).to_comp
    have hcall : Computable (fun c : IneqCode =>
        L.decideInt (φ (Embed.embed (toCode c)).1) (Embed.embed (toCode c)).2) :=
      L.decideInt_comp.comp (hφ.comp (Computable.fst.comp hemb)) (Computable.snd.comp hemb)
    exact Primrec.and.to_comp.comp hv (Primrec.or.to_comp.comp hlt hcall)
  have hdecPred : ComputablePred (fun c : IneqCode => dec c = true) :=
    ⟨inferInstance, hdec.of_eq fun c => by cases h : dec c <;> simp [h]⟩
  refine hdecPred.of_eq fun c => ?_
  have hamem : AMEM (toCode c) ↔ InAlmostEntropicCone c.arity c.vector :=
    AMEM_iff_numerator (toCode c)
  by_cases hv : Algorithm.valid (toCode c)
  · by_cases hlt : c.arity < 2
    · simp only [dec, hv, hlt, decide_true, Bool.true_or, Bool.and_self, true_iff]
      exact hamem.mp (Algorithm.small_valid (toCode c) hv (by change ¬ 2 ≤ c.arity; omega))
    · have h2 : 2 ≤ c.arity := by omega
      have hp : CertGadget.promise (toCode c) := ⟨h2, by rw [CertGadget.real_q]; exact hv⟩
      obtain ⟨_, _, heq, _, _⟩ := Embed.embed_spec hp (hT _ h2) (hden _ (lt_of_lt_of_le (by decide) h2))
      simp only [dec, hv, hlt, decide_true, decide_false, Bool.false_or, Bool.true_and]
      rw [L.decideInt_iff, hspec, ← hamem, ← heq, UpperCut.equal, eq_comm]
  · simp only [dec, hv, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
    exact fun h => hv (Known.almostEntropic_isPolymatroid h)

/-- Theorem 5(a), optimization-program corollary: no algorithm maps $G$ to a finite rational
optimization program (LP, SDP, or polynomial program) whose infimum equals $\beta(G)$
whenever the infimum condition is effectively expressible in `L`. -/
theorem no_optimization_program
    (hY1 : YashfeY1)
    (hT : ∀ n, 2 ≤ n → TightPreservation n)
    (hden : ∀ n, 0 < n → InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n)
    (L : RealFormulaLanguage)
    {Prog : Type} [Primcodable Prog]
    {optVal : Prog → ℝ}
    (toFormula : Prog → L.Formula) (htoF : Computable toFormula)
    (hdef : ∀ P (x : ℝ), L.holds (toFormula P) x ↔ x = optVal P) :
    ¬ ∃ prog : Digraph → Prog, Computable prog ∧ ∀ G, optVal (prog G) = rate G := by
  rintro ⟨prog, hprog, hval⟩
  apply no_first_order_formula hY1 hT hden L
  refine ⟨fun G => toFormula (prog G), htoF.comp hprog, fun G x => ?_⟩
  rw [hdef, hval]

/-- Theorem 5(a), second part: under (Y1), uniform computability of $\beta(G)$
is incompatible with any algorithm mapping $G$ to a nonzero integer annihilating polynomial. -/
theorem uniform_incompatible_with_polynomial
    (hY1 : YashfeY1)
    (hT : ∀ n, 2 ≤ n → TightPreservation n)
    (hden : ∀ n, 0 < n → InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n) :
    ¬ (Render.uniform ∧ UpperCut.PolynomialOutput (fun _ => True)) := by
  rintro ⟨hu, hpoly⟩
  apply hY1
  let toCode : IneqCode → RationalEntropyCode := fun c => (c, 0)
  have htoCode : Primrec toCode := Primrec.id.pair (Primrec.const 0)
  have hgap : UpperCut.Gap (fun x : UpperCut.Pair => (x.2 : ℝ) ≤ rate x.1) := by
    obtain ⟨b, hb, hg⟩ := UpperCut.polynomial_gap hpoly
    exact ⟨b, hb, fun x _ hlt => hg x trivial hlt⟩
  obtain ⟨rEq, hrEq, hrEq_spec⟩ := UpperCut.gap_search (fun _ h => h) hgap
  have hAbove := UpperCut.rate_above hu
  let Y : IneqCode → Prop := fun c =>
    Algorithm.valid (toCode c) ∧ (c.arity < 2 ∨ rEq (Embed.embed (toCode c)))
  let N : IneqCode → Prop := fun c =>
    ¬ Algorithm.valid (toCode c) ∨
      (2 ≤ c.arity ∧ ((Embed.embed (toCode c)).2 : ℝ) < rate (Embed.embed (toCode c)).1)
  have hv_comp : ComputablePred (fun c : IneqCode => Algorithm.valid (toCode c)) :=
    (Algorithm.prim_valid.comp htoCode).computablePred
  have hlt_comp : ComputablePred (fun c : IneqCode => c.arity < 2) :=
    (Primrec.nat_lt.comp IneqCode.prim_arity (Primrec.const 2)).computablePred
  have hge_comp : ComputablePred (fun c : IneqCode => 2 ≤ c.arity) :=
    (Primrec.nat_le.comp (Primrec.const 2) IneqCode.prim_arity).computablePred
  have hemb_comp : Computable (fun c : IneqCode => Embed.embed (toCode c)) :=
    (Embed.prim_embed.comp htoCode).to_comp
  have hY : REPred Y :=
    BetaFromHCG.re_and hv_comp.to_re (BetaFromHCG.re_or hlt_comp.to_re (re_preimage hrEq hemb_comp))
  have hN : REPred N :=
    BetaFromHCG.re_or hv_comp.not.to_re (BetaFromHCG.re_and hge_comp.to_re (re_preimage hAbove hemb_comp))
  have hY_iff (c : IneqCode) : Y c ↔ InAlmostEntropicCone c.arity c.vector := by
    have hamem : AMEM (toCode c) ↔ InAlmostEntropicCone c.arity c.vector :=
      AMEM_iff_numerator (toCode c)
    by_cases hv : Algorithm.valid (toCode c)
    · by_cases hlt : c.arity < 2
      · simp only [Y, hv, hlt, true_or, and_self, true_iff]
        exact hamem.mp (Algorithm.small_valid (toCode c) hv (by change ¬ 2 ≤ c.arity; omega))
      · have h2 : 2 ≤ c.arity := by omega
        have hp : CertGadget.promise (toCode c) := ⟨h2, by rw [CertGadget.real_q]; exact hv⟩
        obtain ⟨_, hle, heq, _, _⟩ := Embed.embed_spec hp (hT _ h2) (hden _ (lt_of_lt_of_le (by decide) h2))
        simp only [Y, hv, hlt, false_or, true_and]
        rw [hrEq_spec _ hle, heq, hamem]
    · simp only [Y, hv, false_and, false_iff]
      exact fun h => hv (Known.almostEntropic_isPolymatroid h)
  have hN_iff (c : IneqCode) : N c ↔ ¬ InAlmostEntropicCone c.arity c.vector := by
    have hamem : AMEM (toCode c) ↔ InAlmostEntropicCone c.arity c.vector :=
      AMEM_iff_numerator (toCode c)
    by_cases hv : Algorithm.valid (toCode c)
    · by_cases h2 : 2 ≤ c.arity
      · have hp : CertGadget.promise (toCode c) := ⟨h2, by rw [CertGadget.real_q]; exact hv⟩
        obtain ⟨_, hle, heq, _, _⟩ := Embed.embed_spec hp (hT _ h2) (hden _ (lt_of_lt_of_le (by decide) h2))
        simp only [N, hv, not_true_eq_false, h2, true_and, false_or]
        rw [← hamem, ← heq, UpperCut.equal, lt_iff_le_and_ne]
        exact ⟨fun h he => h.2 he.symm, fun h => ⟨hle, fun he => h he.symm⟩⟩
      · simp only [N, hv, not_true_eq_false, h2, false_and, or_self, false_iff, not_not]
        exact hamem.mp (Algorithm.small_valid (toCode c) hv h2)
    · simp only [N, hv, not_false_eq_true, true_or, true_iff]
      exact fun h => hv (Known.almostEntropic_isPolymatroid h)
  have hcov : ∀ c, Y c ∨ N c := fun c => by
    rw [hY_iff, hN_iff]; exact em _
  obtain ⟨f, hf, hs⟩ := Algorithm.race hY hN hcov
  have hfPred : ComputablePred (fun c : IneqCode => f c = true) :=
    ⟨inferInstance, hf.of_eq fun c => by cases h : f c <;> simp [h]⟩
  refine hfPred.of_eq fun c => ?_
  constructor
  · intro ht
    exact (hY_iff c).mp ((hs c).1 ht)
  · intro hm
    cases e : f c with
    | true => rfl
    | false => exact ((hN_iff c).mp ((hs c).2 e) hm).elim

/-- Theorem 5(b): under (Y2) (Yashfe 2025, Sec. 7.2, packaged as `Algorithm.WordReduction`),
for every prescribed girth $g_0$, all six obstructions hold on the sparse high-girth
promise class `UpperCut.restricted g`:
(i) exact rate testing $\beta(G) = K$ is neither r.e. nor decidable,
(ii) nonzero gaps $\beta(G) - K > 0$ admit no computable positive lower bound, and
(iii) no algorithm outputs a nonzero annihilating polynomial in $\mathbb{Z}[x]$,
nor computable degree/height bounds, nor computable rational denominator bounds. -/
theorem sparse_high_girth_obstructions
    {W : Type} [Primcodable W] {wp : W → Prop}
    (d : Algorithm.WordReduction wp) (hr : REPred wp) (hu : ¬ ComputablePred wp)
    (hT : ∀ n, 2 ≤ n → TightPreservation n)
    (hden : ∀ n, 0 < n → InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n)
    (g : ℕ) :
    UpperCut.Obstruction (UpperCut.restricted g) := by
  let f : RationalEntropyCode → UpperCut.Pair := fun v => UpperCut.liftPair g (Embed.embed v)
  have hf : Computable f := (UpperCut.p_liftPair g).to_comp.comp Embed.prim_embed.to_comp
  refine UpperCut.obstruct hr hu d.effective hf d.accepts ?_ (fun _ hx => hx.2.2)
  intro w v hv
  have hp := d.promised w v hv
  obtain ⟨hk, hle, heq, _, _⟩ := Embed.embed_spec hp (hT _ hp.1) (hden _ (lt_of_lt_of_le (by decide) hp.1))
  obtain ⟨hres, hshift⟩ := UpperCut.shift g (Embed.embed v) hk hle
  exact ⟨hres, heq.symm.trans hshift.symm⟩

end AlgebraicObstruction

open Lean in
run_cmd do
  for n in #[``AlgebraicObstruction.YashfeY1, ``AlgebraicObstruction.realFormulaLanguage_nonempty,
      ``AlgebraicObstruction.isInfimum_unique, ``AlgebraicObstruction.no_first_order_formula,
      ``AlgebraicObstruction.no_optimization_program,
      ``AlgebraicObstruction.uniform_incompatible_with_polynomial,
      ``AlgebraicObstruction.sparse_high_girth_obstructions] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
