import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDagView

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace IC
variable {n : ℕ} (I : IC n) (c t m : ℕ)
abbrev Word := Fin (2^t)
abbrev Block := Fin I.K → Fin m
abbrev Part (i : Fin n) := Fin (I.w i) → Fin m
def slice (x : I.Block m) (i : Fin n) : I.Part m i :=
  fun k => x (I.frag ⟨i,k⟩)

/-- The index encoder uses only the fragments. All side and source
forwarding paths carry one component of an injective representation. -/
structure Packed where
  side : ∀ i, I.Part m i ↪ (Fin (I.w i*c) → Word t)
  common : I.Block m → Fin I.bc → Word t
  decide : ∀ p ∈ I.demands, ∀ x y, common x = common y →
    (∀ i ∈ p.2, I.slice m x i = I.slice m y i) → I.slice m x p.1 = I.slice m y p.1

namespace Packed

variable {I c t m} (P : I.Packed c t m)

def share (x : I.Block m) (z : I.Relay c) : Word t :=
  P.side z.1 (I.slice m x z.1) z.2.2

def wire (x : I.Block m) (u v : I.Node c) : Word t :=
  match u with
  | .inl _ => match v with
    | .inr (.inl z) => P.share x z
    | _ => ⟨0,Nat.two_pow_pos _⟩
  | .inr (.inl z) => P.share x z
  | .inr (.inr (.inl _)) => match v with
    | .inr (.inr (.inr (.inl j))) => P.common x j
    | _ => ⟨0,Nat.two_pow_pos _⟩
  | .inr (.inr (.inr (.inl j))) => P.common x j
  | .inr (.inr (.inr (.inr _))) => ⟨0,Nat.two_pow_pos _⟩

def flow (x : I.Block m) (u v : Fin (I.V c)) : Word t :=
  if (I.dag c).adj u v then P.wire x ((I.number c).symm u) ((I.number c).symm v)
  else ⟨0,Nat.two_pow_pos _⟩

lemma on_link (x : I.Block m) {u v} (h : I.Link c u v) :
    P.flow x (I.number c u) (I.number c v) = P.wire x u v := by
  simp only [flow,if_pos ((I.adj c _ _).mpr h),Equiv.symm_apply_apply]

lemma disabled (x : I.Block m) (u v : Fin (I.V c))
    (h : ¬(u.val < v.val ∧ (I.dag c).adj u v = true)) : (P.flow x u v).val = 0 := by
  obtain ⟨i,rfl⟩ := (I.number c).surjective u
  obtain ⟨j,rfl⟩ := (I.number c).surjective v
  have hn : (I.dag c).adj (I.number c i) (I.number c j) ≠ true :=
    fun he => h ⟨I.forward c ((I.adj c _ _).mp he),he⟩
  simp [flow,hn]

lemma local_rule (x y : I.Block m) (u : Fin (I.V c))
    (hi : ∀ w, P.flow x w u = P.flow y w u)
    (hs : ∀ i, (I.dag c).src i = u → x i = y i)
    (v : Fin (I.V c)) : P.flow x u v = P.flow y u v := by
  obtain ⟨a,rfl⟩ := (I.number c).surjective u
  obtain ⟨b,rfl⟩ := (I.number c).surjective v
  by_cases hab : I.Link c a b
  · rw [P.on_link x hab,P.on_link y hab]
    have him (w) (hw : I.Link c w a) : P.wire x w a = P.wire y w a := by
      simpa only [P.on_link _ hw] using hi (I.number c w)
    cases hab with
    | source i k =>
      have e : I.slice m x i = I.slice m y i := funext fun j =>
        hs (I.frag ⟨i,j⟩) (I.src c _)
      exact congrFun (congrArg (P.side i) e) k
    | side i p k _ =>
      have e : I.slice m x i = I.slice m y i := funext fun j =>
        hs (I.frag ⟨i,j⟩) (I.src c _)
      exact congrFun (congrArg (P.side i) e) k
    | feed i k => exact him _ (.source i k)
    | deliver i p k h => exact him _ (.side i p k h)
    | encode j =>
      have hxy : x = y := by
        funext z
        obtain ⟨⟨i,k⟩,rfl⟩ := I.frag.surjective z
        have e : I.slice m x i = I.slice m y i :=
          (P.side i).injective (funext fun a => him _ (.feed i a))
        exact congrFun e k
      rw [hxy]
    | fan j p => exact him _ (.encode j)
  have hn := mt (I.adj c _ _).mp hab
  simp [flow,hn]

def observation (v : Fin (I.V c)) (x : I.Block m) (u : Fin (I.V c)) := P.flow x u v

lemma recover (x y : I.Block m) (v : Fin (I.V c)) (i : Fin I.K)
    (hd : (I.dag c).dem v i = true) (h : P.observation v x = P.observation v y) : x i = y i := by
  obtain ⟨a,rfl⟩ := (I.number c).surjective v
  obtain ⟨j,rfl⟩ := I.frag.surjective i
  rw [I.dem] at hd
  have him (w) (hw : I.Link c w a) : P.wire x w a = P.wire y w a := by
    simpa only [observation,P.on_link _ hw] using congrFun h (I.number c w)
  cases hd with
  | ask p k =>
    have hb : P.common x = P.common y := funext fun j => him _ (.fan j p)
    have he := P.decide p.val p.property x y hb (fun i hi =>
      (P.side i).injective (funext fun a => him _ (.deliver i p a hi)))
    exact congrFun he k

def output [NeZero m] (v : Fin (I.V c)) (i : Fin I.K)
    (inc : Fin (I.V c) → Word t) (_ : I.Block m) : Fin m :=
  Function.invFun (P.observation v) inc i

theorem correct [NeZero m] (x : I.Block m) (v : Fin (I.V c)) (i : Fin I.K)
    (hd : (I.dag c).dem v i = true) :
    P.output v i (fun w => P.flow x w v) x = x i :=
  P.recover _ x v i hd (Function.invFun_eq ⟨x,rfl⟩)

end Packed
end IC

open Lean in
run_cmd do
  for n in #[``IC.Packed.disabled, ``IC.Packed.local_rule, ``IC.Packed.correct] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
