import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.Model
import InfoTheory.Known.Channels
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]


def Ordered (A : DMC X Y) (B : DMC X Z) (C : DMC X T) (P : ProbDist X) (a b c : ℝ) : Prop :=
  ∃ l : Tower X, l.outer.mix = P ∧ a ≤ l.avg A ∧ b ≤ l.middle B ∧ c ≤ l.outer.info C

structure Orders (A : DMC X Y) (B : DMC X Z) (C : DMC X T) (P : ProbDist X) (a b c : ℝ) : Prop where
  abc : Ordered A B C P a b c
  acb : Ordered A C B P a c b
  bac : Ordered B A C P b a c
  bca : Ordered B C A P b c a
  cab : Ordered C A B P c a b
  cba : Ordered C B A P c b a
  same : MC A B → ∃ l : Tower X, l.outer.mix = P ∧
    a ≤ l.avg A ∧ b ≤ l.middle B ∧ c ≤ l.outer.info C ∧ a+b ≤ l.outer.avg A

def Fano (A : DMC X Y) (B : DMC X Z) (C : DMC X T) :=
  ∀ r ∈ capacity A B C, Positive r ∧ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
    ∃ P, Orders (A.power n) (B.power n) (C.power n) P
      (n*(r.1-ε)) (n*(r.2.1-ε)) (n*(r.2.2-ε))

def Scaled (A : DMC X Y) (B : DMC X Z) :=
  ∀ {t d : ℝ}, t ∈ Icc (0:ℝ) 1 → (∀ P, t*A.mutualInfo P - B.mutualInfo P ≤ d) →
    ∀ (n : ℕ) (P : ProbDist (Fin n → X)),
      t*(A.power n).mutualInfo P ≤ (B.power n).mutualInfo P + n*d

lemma lift_mc {A : DMC X Y} {B : DMC X Z} (h : MC A B) (s : Scaled B A) (n : ℕ) :
    MC (A.power n) (B.power n) := by
  intro P
  have k := s (t:=1) (d:=0) (by simp) (fun Q => by simpa using sub_nonpos.mpr (h Q)) n P
  simpa using k

lemma tower_mc {A : DMC X Y} {B : DMC X Z} (h : MC A B) (l : Tower X) :
    l.avg B ≤ l.avg A :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (h _) ((l.inner i).weight.nonneg j)) (l.weight.nonneg i)

lemma ordered_sum {A : DMC X Y} {B : DMC X Z} {C : DMC X T} {P : ProbDist X}
    {a b c : ℝ} (h : Orders A B C P a b c) (hAB : MC A B) (hBC : MC B C) :
    a+b+c ≤ A.mutualInfo P := by
  obtain ⟨l,rfl,hc,hb,ha⟩ := h.cba
  have e : l.outer.avg B ≤ l.outer.avg A := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hAB _) (l.weight.nonneg i)
  unfold Tower.middle at hb
  unfold Layer.info at ha
  linarith [tower_mc hBC l]

open Lean in
run_cmd do
  for n in #[``Ordered, ``Orders, ``Fano, ``Scaled, ``lift_mc, ``tower_mc, ``ordered_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
