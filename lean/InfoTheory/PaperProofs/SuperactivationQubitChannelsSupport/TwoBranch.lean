import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Branches
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {X A B E Y : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype E] [Fintype Y]
    [DecidableEq X] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq Y]
    (N : Chan X B E)

/-- For a purification on A X Y the entropy of AB equals that of EY. -/
def infoB (M : Matrix (X × Y) A ℂ) :=
  S (Mᴴ * M) + S (rhoB (post N (loseV Y) M)) - S (rhoE (post N (loseV Y) M))

/-- For a purification on A X Y the entropy of AE equals that of BY. -/
def infoE (M : Matrix (X × Y) A ℂ) :=
  S (Mᴴ * M) + S (rhoE (post N (sendV Y) M)) - S (rhoB (post N (sendV Y) M))

lemma branches_cancel (M : Matrix (X × Y) A ℂ) :
    coh (post N (sendV Y) M) + coh (post N (loseV Y) M) =
      infoB N M - infoE N M := by
  rw [infoB,infoE,coh,coh]; ring

variable {m : ℕ} (M : Matrix (X × Pair m) A ℂ)

def encodeTwo (M : Matrix (X × Pair m) A ℂ) := ((1 : Op X) ⊗ₖ basisMap two) * M

lemma encodeTwo_pure (h : Pure M) : Pure (encodeTwo M) :=
  h.apply (iso_left X (basisMap_iso (two_inj m)))

lemma half_norm : Complex.normSq halfAmp = 1/2 := by
  have h : (Complex.normSq halfAmp : ℂ) = 1 / 2 := by
    rw [← Complex.mul_conj,conj_halfAmp,halfAmp_sq]
  simpa using congrArg Complex.re h

lemma quarter_norm : Complex.normSq (1/2) = 1/4 := by norm_num

/-- The side input is given in the orthonormal off-diagonal symmetric basis,
so that (split m).V maps a pair to the normalized sum of its two orderings. -/
theorem two_branch :
    (N.tensor (damping.power m)).ic (encodeTwo M * (encodeTwo M)ᴴ) =
      (1/2) * coh (post N (split m).V M) + (1/4) * (infoB N M - infoE N M) := by
  rw [Chan.coherent]
  change coh (post N (damping.power m).V (((1 : Op X) ⊗ₖ basisMap two) * M)) = _
  rw [post_pre,two_operator,post_add,post_add,post_scale,post_scale,post_scale]
  have h₁ := (post_apart N _ _ M (apart_de m)).scale (1/2) (1/2)
  have h₂ := (post_apart N _ _ M (apart_ds m)).scale (1/2) halfAmp
  have h₃ := (post_apart N _ _ M (apart_es m)).scale (1/2) halfAmp
  rw [(h₁.add h₂).coh_add,h₃.coh_add,coh_scale,coh_scale,coh_scale,quarter_norm,half_norm,
    delivered,erased,separated,coh_post_map _ _ _ (basisMap_iso (two_inj m)) (vacuum_iso m),
    coh_post_map _ _ _ (vacuum_iso m) (basisMap_iso (two_inj m)),
    coh_post_map _ _ _ (basisMap_iso (rail_inj m)) (basisMap_iso (rail_inj m)),← branches_cancel]
  ring


open Lean in
run_cmd do
  for n in #[``infoB, ``infoE, ``branches_cancel, ``encodeTwo, ``encodeTwo_pure, ``half_norm, ``quarter_norm, ``two_branch] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
