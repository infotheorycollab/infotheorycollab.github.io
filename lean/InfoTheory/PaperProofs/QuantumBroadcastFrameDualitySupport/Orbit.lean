import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.OrbitGroup

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set
open scoped Classical

namespace Orbit
variable {I : Type}

def Normal (g : Assignment I) := ∀ i v, g (fun _ => v) i = false
def Local (g : Assignment I) := ∃ p : Flips I, ∀ u i, g u i = p i (u i)
def flip (p : Flips I) (g : Assignment I) : Assignment I := fun u i => g u i ^^ p i (u i)
def ends (g : Assignment I) : Flips I := fun i v => g (fun _ => v) i
def normalize (g : Assignment I) : Assignment I := flip (ends g) g

lemma normalized (g : Assignment I) : Normal (normalize g) := by
  intro i v
  simp [normalize,flip,ends]

lemma unique (g : Assignment I) (p : Flips I) (h : Normal (flip p g)) : p = ends g := by
  funext i v
  have hv : (ends g i v ^^ p i v) = false := h i v
  exact (show ∀ a b : Bool, (a ^^ b) = false → b = a by decide) _ _ hv

lemma fixed {g : Assignment I} (hg : Normal g) : normalize g = g := by
  funext u i
  simp [normalize,flip,ends,hg i (u i)]

lemma normalize_flip (p : Flips I) (g : Assignment I) :
    normalize (flip p g) = normalize g := by
  funext u i
  simp only [normalize,flip,ends]
  exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (c ^^ b)) = (a ^^ c) by decide) _ _ _

theorem local_iff (g : Assignment I) : Local g ↔ normalize g = fun _ _ => false := by
  constructor
  · rintro ⟨p,hp⟩
    funext u i
    simp [normalize,flip,ends,hp]
  intro h
  refine ⟨ends g,fun u i => ?_⟩
  have he := congrFun (congrFun h u) i
  exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ he

def relabel (a : Signed I) (g : Assignment I) : Assignment I :=
  fun u i => g ((a⁻¹).apply u) (a.src i)
def act (a : Lift I) (g : Assignment I) := flip a.p (relabel a.base g)

lemma relabel_one (g : Assignment I) : relabel 1 g = g := by
  funext u i
  rw [relabel,inv_one,Signed.unit]
  rfl

lemma relabel_mul (a b : Signed I) (g : Assignment I) :
    relabel (a*b) g = relabel a (relabel b g) := by
  funext u i
  simp only [relabel,mul_inv_rev,Signed.product]
  rfl

lemma relabel_flip (a : Signed I) (p : Flips I) (g : Assignment I) :
    relabel a (flip p g) =
    flip (fun i x => p (a.src i) (x ^^ a.h i)) (relabel a g) := by
  funext u i
  change (g _ _ ^^ p (a.src i) (a.inverse.apply u (a.src i))) = _
  simp [Signed.apply,Signed.inverse,flip,relabel]

lemma act_product (a b : Lift I) (g : Assignment I) :
    act (a*b) g = act a (act b g) := by
  change act (a.compose b) g = _
  simp only [act,Lift.compose,relabel_mul,relabel_flip]
  funext u i
  simp [flip]

lemma step (a : Signed I) (g : Assignment I) :
    normalize (relabel a (normalize g)) = normalize (relabel a g) := by
  change normalize (relabel a (flip (ends g) g)) = _
  rw [relabel_flip,normalize_flip]

abbrev Representatives (I : Type) := {g : Assignment I // Normal g}

instance : MulAction (Signed I) (Representatives I) where
  smul a g := ⟨normalize (relabel a g.val), normalized _⟩
  one_smul g := by
    apply Subtype.ext
    change normalize (relabel 1 g.val) = _
    rw [relabel_one,fixed g.property]
  mul_smul a b g := by
    apply Subtype.ext
    change normalize (relabel (a*b) g.val) = normalize (relabel a (normalize (relabel b g.val)))
    rw [step,relabel_mul]

lemma local_act (a : Lift I) (g : Assignment I) : Local (act a g) ↔ Local g := by
  have f (s : Signed I) (y : Assignment I) (h : Local y) : Local (relabel s y) := by
    rw [local_iff,← step,(local_iff y).mp h]
    exact fixed (fun _ _ => rfl)
  rw [local_iff,act,normalize_flip,← local_iff]
  constructor
  · intro h
    have e := f a.base⁻¹ _ h
    rwa [← relabel_mul,inv_mul_cancel,relabel_one] at e
  exact f _ _

end Orbit

open Lean in
run_cmd do
  for n in #[``Orbit.unique, ``Orbit.local_iff, ``Orbit.step, ``Orbit.act_product, ``Orbit.local_act] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
