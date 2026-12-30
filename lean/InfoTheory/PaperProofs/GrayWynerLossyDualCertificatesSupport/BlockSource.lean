import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RateMinimum
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Equivalence
import InfoTheory.Bridge.ChannelCoding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Moments Bridge
namespace Block
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (n : ℕ) (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

def channel (x : Fin n → X) := piProdDist (fun i => W (x i))

def total (x : Fin n → X) (y : Fin n → Y) := ∑ i, d (x i) (y i)

def layer := Layer.ofChannel (channel n W) (total n d)

theorem positive (hd : ∀ x y, 0 ≤ d x y) :
    ∀ r ∈ simplex (Fin n → X), 0 ≤ (layer n W d).e r :=
  Posterior.bayes_nonneg _ _ (fun x y => Finset.sum_nonneg fun i _ => hd (x i) (y i))

def feasible (D F : ℝ) : Set ℝ :=
  {R | pack R 0 0 (n*D) (n*F) ∈ Signal.inner (iidDist p n)
    (channel n W) (channel n V) (total n d) (total n e)}

theorem rates_eq (D F : ℝ) :
    feasible n p W V d e D F = Broadcast.rates (layer n W d) (layer n V e)
      (iidDist p n).pmf (n*D) (n*F) := by
  unfold feasible
  rw [Signal.inner_eq]
  rfl

theorem strong (hd : ∀ x y, 0 ≤ d x y) (he : ∀ x u, 0 ≤ e x u)
    {D F : ℝ} (h : (feasible n p W V d e D F).Nonempty) :
    let A := layer n W d
    let B := layer n V e
    let q := (iidDist p n).pmf
    let R := sInf (feasible n p W V d e D F)
    IsLeast (feasible n p W V d e D F) R ∧
    IsLUB {t | ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧
      IsGreatest (Broadcast.V A B q (n*D) (n*F) a b '' Icc (0:ℝ) 1) t} R := by
  dsimp only
  rw [rates_eq] at h ⊢
  have hq : (iidDist p n).pmf ∈ simplex _ := ⟨(iidDist p n).nonneg,(iidDist p n).sum_one⟩
  have ha := positive n W d hd
  have hb := positive n V e he
  have H := Broadcast.formula _ _ _ hq ha hb h
  refine ⟨Broadcast.attained _ _ _ h,?_⟩
  convert H using 1
  ext t
  constructor
  · rintro ⟨a,b,hx,hy,ht⟩
    exact ⟨a,b,hx,hy,ht.unique (Broadcast.maximum _ _ _ hq ha hb _ _ a b hx hy)⟩
  · rintro ⟨a,b,hx,hy,rfl⟩
    exact ⟨a,b,hx,hy,Broadcast.maximum _ _ _ hq ha hb _ _ a b hx hy⟩

end Block

open Lean in
run_cmd do
  for n in #[``Block.positive, ``Block.rates_eq, ``Block.strong] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
