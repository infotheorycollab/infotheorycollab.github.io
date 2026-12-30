import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapZero
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Joint
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapLimits
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapUpper
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapModel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap.Limits
open Filter Topology
open scoped Classical

open Reduction Segments Continuity

/-- Every finite joint law, without a bound on input or output alphabet sizes. -/
structure Channel where
  X : Type
  Z : Type
  D : Fin 2 → Type
  [fx : Fintype X]
  [fz : Fintype Z]
  [fd : ∀ i, Fintype (D i)]
  [nx : Nonempty X]
  [nz : Nonempty Z]
  [nd : ∀ i, Nonempty (D i)]
  W : DMC X ((∀ i, D i) × Z)

attribute [instance] Channel.fx Channel.fz Channel.fd Channel.nx Channel.nz Channel.nd

def Channel.out (w : Channel) (i : Fin 2) := project w.W (fun y => y.1 i)
def Channel.spy (w : Channel) := project w.W Prod.snd
def Channel.C (w : Channel) := CEG (w.out 0) (w.out 1) w.spy
def Channel.Y (w : Channel) := YAG (w.out 0) (w.out 1) w.spy
def Channel.S (w : Channel) := capacity (D := w.D) w.out w.spy
def Channel.admissible (w : Channel) := PositiveRows w.W ∧ RationalRows w.W

/-- External single-user characterization and YAG achievability. -/
structure Inputs : Prop where
  ck : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (V : DMC X Y) (E : DMC X Z), CK V E
  yag : ∀ w : Channel, w.Y ≤ w.S

theorem channel_floor (h : Inputs) (w : Channel) :
    w.C ≤ w.Y ∧ w.Y ≤ w.S ∧ w.S ≤ 2 * w.C := by
  obtain ⟨hl,hu⟩ := two_receiver_floor (w.out 0) (w.out 1) w.spy (h.ck _ _) (h.ck _ _)
  refine ⟨hu,h.yag w,?_⟩
  have hx : 0 ≤ single (w.out 0) w.spy :=
    Segments.nonneg (K := 1) (D := fun _ => w.D 0) (fun _ => w.out 0) w.spy
  have hy : 0 ≤ single (w.out 1) w.spy :=
    Segments.nonneg (K := 1) (D := fun _ => w.D 1) (fun _ => w.out 1) w.spy
  have hs : w.S ≤ min (single (w.out 0) w.spy) (single (w.out 1) w.spy) :=
    le_min (Segments.upper (D := w.D) w.out w.spy 0) (Segments.upper (D := w.D) w.out w.spy 1)
  change _ ≤ 2 * CEG _ _ _
  by_cases hp : 0 < w.S
  · have a := hp.trans_le (hs.trans (min_le_left _ _))
    have b := hp.trans_le (hs.trans (min_le_right _ _))
    have hc := lt_of_lt_of_le (by positivity) hl
    obtain ⟨hr,hr'⟩ := harmonic_ratio hp hs hl
    exact (div_le_iff₀ hc).mp (hr.trans hr')
  · have hh := le_trans (by positivity) hl
    linarith

variable {q : ℕ}

def family (hq : 2 ≤ q) (r : ℝ) : Channel := by
  haveI : NeZero q := ⟨by omega⟩
  exact { X := Letter q, Z := Alphabet q, D := fun _ => Fin q, W := product (D := fun _ => Fin q) (legitimate q) (path hq r) }

lemma family_out (hq : 2 ≤ q) (r : ℝ) :
    (family hq r).out = legitimate q := by
  funext j
  exact receiver_product (D := fun _ => Fin q) (legitimate q) (path hq r) j

lemma family_spy (hq : 2 ≤ q) (r : ℝ) :
    (family hq r).spy = path hq r := eve_product (D := fun _ => Fin q) (legitimate q) (path hq r)

lemma family_C (hq : 2 ≤ q) (r : ℝ) :
    (family hq r).C = CEG (reveal Prod.fst) (reveal Prod.snd) (path hq r) := by
  rw [Channel.C,family_out,family_spy]; rfl

lemma family_Y (hq : 2 ≤ q) (r : ℝ) :
    (family hq r).Y = YAG (reveal Prod.fst) (reveal Prod.snd) (path hq r) := by
  rw [Channel.Y,family_out,family_spy]; rfl

lemma family_S (hq : 2 ≤ q) (r : ℝ) :
    (family hq r).S = capacity (D := fun _ => Fin q) (legitimate q) (path hq r) := by
  rw [Channel.S,family_out,family_spy]; rfl

abbrev Joint (q : ℕ) := DMC (Letter q) ((Fin 2 → Fin q) × Alphabet q)

def jointPath (hq : 2 ≤ q) (r : ℝ) : Joint q :=
  product (D := fun _ => Fin q) (legitimate q) (path hq r)

def jointCEG (W : Joint q) :=
  CEG (project W (fun y => y.1 0)) (project W (fun y => y.1 1)) (project W Prod.snd)

local instance jointTopology : TopologicalSpace (Joint q) :=
  TopologicalSpace.induced DMC.trans inferInstance

lemma jointPath_tendsto (hq : 2 ≤ q) :
    Tendsto (jointPath hq) (𝓝[>] 0) (𝓝 (jointPath hq 0)) := by
  have ht := tendsto_path hq
  rw [nhds_induced,tendsto_comap_iff] at ht ⊢
  apply tendsto_pi_nhds.mpr; intro x
  apply tendsto_pi_nhds.mpr; intro z
  exact tendsto_const_nhds.mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht x) z.2)

theorem joint_jump (hq : 2 ≤ q)
    (h : Estimates (log2 q) (Channel.C ∘ family hq) (Channel.Y ∘ family hq)
      (Channel.S ∘ family hq)) :
    ¬ ContinuousAt jointCEG (jointPath hq 0) := by
  intro hc
  have hh := tendsto_nhds_unique (ceg_limit h) (hc.tendsto.comp (jointPath_tendsto hq))
  change log2 q / 4 = (Channel.C ∘ family hq) 0 at hh
  linarith [h.zero,h.pos]

open Lean in
run_cmd do
  for n in #[``channel_floor, ``family_out, ``family_spy, ``family_C, ``family_Y, ``family_S, ``jointPath_tendsto, ``joint_jump] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap.Limits
end
