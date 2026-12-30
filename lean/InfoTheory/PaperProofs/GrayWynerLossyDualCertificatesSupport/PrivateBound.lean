import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.DecoderMaps
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Strong
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Moments
variable {X : Type} [Fintype X] {q : X → ℝ}

/-- A uniform private alphabet bound that applies separately at each
common-label value. Null common labels are harmless. -/
def Reduces (A : Layer X) (n : ℕ) : Prop :=
  ∀ {r : X → ℝ} (s : Split r), ∃ t : Split r, t.n = n ∧
    s.avg A.H ≤ t.avg A.H ∧ t.avg A.e ≤ s.avg A.e

theorem decoder_bound {Z Y : Type} [Fintype Z] [Fintype Y] [Nonempty Y]
    (W : X → ProbDist Z) (d : X → Y → ℝ) :
    Reduces (Layer.ofChannel W d) (Fintype.card Y ^ Fintype.card Z) :=
  fun s => Posterior.reduce_private W d s

theorem improve {A : Layer X} {n : ℕ} (h : Reduces A n)
    (s : Split q) (u : ∀ i, Split (s.r i)) :
    ∃ v : ∀ i, Split (s.r i), (∀ i, (v i).n = n) ∧
      A.priv s v ≤ A.priv s u ∧ A.distortion s v ≤ A.distortion s u := by
  choose v hn he hd using fun i => h (u i)
  exact ⟨v,hn,sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (he i) _) (s.weights.1 i),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (s.weights.1 i)⟩

theorem small_alphabets {A B : Layer X} {n m : ℕ}
    (ha : Reduces A n) (hb : Reduces B m) (p : Point) :
    p ∈ region A B q ↔ ∃ t : Tree q, t.root.n ≤ Fintype.card X + 6 ∧
      (∀ i, (t.first i).n = n) ∧ (∀ i, (t.second i).n = m) ∧ admits A B t p := by
  rw [region_iff]
  constructor
  · rintro ⟨t,ht,hp,⟨hx,hy,hz,h₁,h₂,h₃⟩,h₄,h₅⟩
    obtain ⟨r,hr,hu,hd⟩ := improve ha t.root t.first
    obtain ⟨s,hs,hv,he⟩ := improve hb t.root t.second
    refine ⟨⟨t.root,r,s⟩,ht,hr,hs,hp,⟨hx,hy,hz,?_,?_,?_⟩,hd.trans h₄,he.trans h₅⟩
    · exact (add_le_add le_rfl hu).trans h₁
    · exact (add_le_add le_rfl hv).trans h₂
    · exact (add_le_add (add_le_add le_rfl hu) hv).trans h₃
  · rintro ⟨t,ht,_,_,h⟩
    exact ⟨t,ht,h⟩

end Moments

open Lean in
run_cmd do
  for n in #[``Moments.decoder_bound, ``Moments.improve, ``Moments.small_alphabets] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
