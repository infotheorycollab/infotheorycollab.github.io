import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SignalInfo
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PrivateBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set RateLP Moments
namespace Signal
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ) {n l k : ℕ}

/-- The two encoder marginals determine all rates and distortion costs.
The private labels can be drawn independently conditional on x and i. -/
def covers (a : Signal X n) (b : Fin n → Signal X l) (c : Fin n → Signal X k)
    (R : Point) : Prop :=
  let A := condMutualInfo (commonLaw p W a)
  let B := condMutualInfo (commonLaw p V a)
  let C := condMutualInfo (privateLaw p W a b)
  let D := condMutualInfo (privateLaw p V a c)
  (∀ i, 0 ≤ R i) ∧ feasible (A+C) (B+D) (max A B+C+D) (R 0) (R 1) (R 2) ∧
  (∃ g, expected p W d a b g ≤ R 3) ∧ (∃ g, expected p V e a c g ≤ R 4)

def inner := {R | ∃ n l k : ℕ, ∃ (a : Signal X n) (b : Fin n → Signal X l)
  (c : Fin n → Signal X k), covers p W V d e a b c R}

private theorem least_iff {I : Type} {g : I → ℝ} {r t : ℝ} (h : IsLeast (range g) r) :
    (∃ i, g i ≤ t) ↔ r ≤ t := by
  constructor
  · rintro ⟨i,hi⟩
    exact (h.2 ⟨i,rfl⟩).trans hi
  · intro ht
    obtain ⟨i,hi⟩ := h.1
    exact ⟨i,hi.le.trans ht⟩

theorem covers_iff {a : Signal X n} {b : Fin n → Signal X l} {c : Fin n → Signal X k}
    {s : Coordinates p.pmf n} {t : ∀ i, Coordinates (s.r i) l}
    {u : ∀ i, Coordinates (s.r i) k} (ha : s.realizes a)
    (hb : ∀ i, (t i).realizes (b i)) (hc : ∀ i, (u i).realizes (c i)) (R : Point) :
    covers p W V d e a b c R ↔
    admits (Layer.ofChannel W d) (Layer.ofChannel V e)
      (Tree.mk s.split (fun i => (t i).split) (fun i => (u i).split)) R := by
  unfold covers
  dsimp only
  rw [common_info p W d ha,common_info p V e ha,private_info p W d ha hb,
    private_info p V e ha hc,least_iff (least_distortion p W d ha hb),
    least_iff (least_distortion p V e ha hc)]
  rfl

theorem to_body : inner p W V d e ⊆ region (Layer.ofChannel W d) (Layer.ofChannel V e) p.pmf := by
  rintro R ⟨n,l,k,a,b,c,h⟩
  obtain ⟨s,ha⟩ := Coordinates.exists_coordinates (q := p.pmf) ⟨p.nonneg,p.sum_one⟩ a
  choose t hb using fun i => Coordinates.exists_coordinates (s.hr i) (b i)
  choose u hc using fun i => Coordinates.exists_coordinates (s.hr i) (c i)
  have ht := (covers_iff p W V d e ha hb hc R).mp h
  let A := Layer.ofChannel W d
  let B := Layer.ofChannel V e
  let tree : Tree p.pmf := ⟨s.split,fun i => (t i).split,fun i => (u i).split⟩
  exact ⟨profile A B tree,(body_iff A B).mpr ⟨tree,rfl⟩,(meets_iff A B tree R).mpr ht⟩

end Signal

open Lean in
run_cmd do
  for n in #[``Signal.covers_iff, ``Signal.to_body] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
