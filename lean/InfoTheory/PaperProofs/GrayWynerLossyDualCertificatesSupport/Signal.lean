import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Realization
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset
variable {X : Type} [Fintype X] {q : X → ℝ} {n : ℕ}

abbrev Signal (X : Type) (n : ℕ) := X → ProbDist (Fin n)

/-- Posterior coordinates indexed by the actual label alphabet. -/
structure Coordinates (q : X → ℝ) (n : ℕ) where
  w : Fin n → ℝ
  r : Fin n → X → ℝ
  hw : w ∈ simplex (Fin n)
  hr : ∀ i, r i ∈ simplex X
  hm : (∑ i, w i • r i) = q

namespace Coordinates

def split (s : Coordinates q n) : Split q := ⟨n,s.w,s.r,s.hw,s.hr,s.hm⟩

def realizes (s : Coordinates q n) (a : Signal X n) :=
  ∀ x i, q x * (a x).pmf i = s.w i * s.r i x

theorem exists_signal (s : Coordinates q n) : ∃ a : Signal X n, s.realizes a :=
  ⟨fun x => ⟨s.split.encoder x,(s.split.encoder_simplex x).1,(s.split.encoder_simplex x).2⟩,
    s.split.encoder_joint⟩

theorem exists_coordinates (hq : q ∈ simplex X) (a : Signal X n) :
    ∃ s : Coordinates q n, s.realizes a := by
  obtain ⟨w,r,hw,hr,hm,he⟩ := Split.disintegrate hq
    (fun i x => q x * (a x).pmf i) (fun i x => mul_nonneg (hq.1 x) ((a x).nonneg i))
    (fun x => by rw [← mul_sum,(a x).sum_one,mul_one])
  exact ⟨⟨w,r,hw,hr,hm⟩,fun x i => (he i x).symm⟩

theorem repack (s : Split q) (h : s.n = n) :
    ∃ t : Coordinates q n, t.split = s := by
  subst n
  exact ⟨⟨s.w,s.r,s.weights,s.rows,s.mean⟩,rfl⟩

end Coordinates

namespace Signal
variable {Z : Type} [Fintype Z] {m : ℕ}

def commonLaw (p : ProbDist X) (W : X → ProbDist Z) (a : Signal X n) :
    ProbDist (X × Fin n × Z) where
  pmf t := p.pmf t.1 * (a t.1).pmf t.2.1 * (W t.1).pmf t.2.2
  nonneg t := mul_nonneg (mul_nonneg (p.nonneg _) ((a _).nonneg _)) ((W _).nonneg _)
  sum_one := by
    simp only [Fintype.sum_prod_type,← mul_sum,ProbDist.sum_one,mul_one]

def privateLaw (p : ProbDist X) (W : X → ProbDist Z) (a : Signal X n)
    (b : Fin n → Signal X m) : ProbDist (X × Fin m × Fin n × Z) where
  pmf t := p.pmf t.1 * (a t.1).pmf t.2.2.1 * (b t.2.2.1 t.1).pmf t.2.1 *
    (W t.1).pmf t.2.2.2
  nonneg t := mul_nonneg (mul_nonneg (mul_nonneg (p.nonneg _) ((a _).nonneg _))
    ((b _ _).nonneg _)) ((W _).nonneg _)
  sum_one := by
    simp only [Fintype.sum_prod_type,← mul_sum,ProbDist.sum_one,mul_one]
    refine Eq.trans (sum_congr rfl ?_) p.sum_one
    intro x _
    rw [sum_comm]
    simp only [← mul_sum,ProbDist.sum_one,mul_one]

end Signal

open Lean in
run_cmd do
  for n in #[``Coordinates.exists_signal, ``Coordinates.exists_coordinates, ``Coordinates.repack, ``Signal.commonLaw, ``Signal.privateLaw] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
