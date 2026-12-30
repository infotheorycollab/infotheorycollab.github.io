import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerEntropy

/-! Finite random variables over a common probability space. -/
noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def Det (x : Ω → A) (y : Ω → B) := ∀ i j, y i = y j → x i = x j

variable (P : ProbDist Ω) (x : Ω → A) (y : Ω → B) (z : Ω → C)

def info := H P x + H P y - H P (pair x y)
def cinfo := given P x z - given P x (pair y z)

theorem H_flip : H P (pair x y) = H P (pair y x) := by
  apply H_eq
  simp [pair, and_comm]

theorem info_flip : info P x y = info P y x := by
  rw [info, info, H_flip P x y, add_comm]

theorem info_nonnegative : 0 ≤ info P x y := by
  have h : H P (pair x y) + H P (fun _ => ()) ≤ H P x + H P y :=
    H_sub P (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ a b => Prod.ext a b)
  have hg : 0 ≤ H P (fun _ => ()) := shannonEntropy_nonneg _
  unfold info
  linarith

theorem info_eq : info P x y = H P x - given P x y := by
  unfold info given
  ring

theorem cinfo_nonnegative : 0 ≤ cinfo P x y z :=
  sub_nonneg.mpr (given_le P x fun _ _ e => congrArg Prod.snd e)

theorem cinfo_flip : cinfo P x y z = cinfo P y x z := by
  have h : H P (pair x (pair y z)) = H P (pair y (pair x z)) := by
    apply H_eq
    simp only [pair, Prod.mk.injEq]
    tauto
  unfold cinfo given
  rw [h]
  ring

theorem cinfo_bound : cinfo P x y z ≤ given P x z :=
  sub_le_self _ (given_nonneg P _ _)

theorem info_chain : info P x (pair y z) = info P x z + cinfo P x y z := by
  rw [info_eq, info_eq P x z, cinfo]
  ring

theorem info_le (h : Det y z) : info P x y ≤ info P x z := by
  rw [info_eq, info_eq P x z]
  exact sub_le_sub_left (given_le P x h) _

theorem cinfo_det (h : Det z y) : cinfo P x y z = info P x y - info P x z := by
  have e : info P x (pair y z) = info P x y := le_antisymm
    (info_le P _ _ _ fun i j e => Prod.ext e (h i j e))
    (info_le P _ _ _ fun _ _ e => congrArg Prod.fst e)
  rw [info_chain] at e
  linarith

theorem cinfo_le (w : Ω → D) (h : Det y w) :
    cinfo P x y z ≤ cinfo P x w z := by
  unfold cinfo
  apply sub_le_sub_left
  apply given_le
  intro i j e
  exact Prod.ext (h i j (congrArg Prod.fst e)) (congrArg (@Prod.snd D C) e)

theorem given_le_H : given P x y ≤ H P x := by
  have h := info_nonnegative P x y
  rw [info_eq] at h
  linarith

/-- Entropy form of single-shot noise forwarding. This holds for every
joint law in which U is independent of (X,Z), without a restriction on V. -/
theorem single_shot (v : Ω → D) (hu : info P y (pair x z) = 0) :
    info P x (pair y v) + cinfo P z v x + info P y v ≤ H P v := by
  have h : H P (pair y (pair x z)) + H P (pair x v) ≤
      H P (pair x (pair y v)) + H P (pair z (pair v x)) := by
    apply H_sub <;> simp only [pair, Prod.mk.injEq] <;> grind
  unfold info at hu ⊢
  unfold cinfo given
  rw [H_flip P z x, H_flip P v x]
  linarith


open Lean in
run_cmd do
  for n in #[``single_shot, ``cinfo_le, ``cinfo_det, ``cinfo_flip, ``info_chain, ``info_le, ``given_le_H] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
