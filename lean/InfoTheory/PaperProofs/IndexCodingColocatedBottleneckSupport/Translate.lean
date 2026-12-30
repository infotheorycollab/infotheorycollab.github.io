import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Coloring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}

theorem translate_cover [Fintype A] (shift : A → A → A)
    (hi : ∀ x, Function.Injective (shift x)) (S : Finset A) (k : ℕ)
    (h : Fintype.card A * (Fintype.card A - S.card)^k < Fintype.card A ^ k) :
    ∃ f : Fin k → A, ∀ x, ∃ j, shift x (f j) ∈ S := by
  by_contra! hn
  choose miss hm using hn
  let code (f : Fin k → A) : A × (Fin k → ↥(Sᶜ)) :=
    (miss f,fun j => ⟨shift (miss f) (f j),mem_compl.mpr (hm f j)⟩)
  have hinj : Function.Injective code := by
    intro f g he
    have e : miss f = miss g := congrArg Prod.fst he
    funext j
    have hh : shift (miss f) (f j) = shift (miss g) (g j) :=
      congrArg Subtype.val (congrFun (congrArg Prod.snd he) j)
    rw [e] at hh
    exact hi _ hh
  have hc := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_compl] at hc
  exact h.not_ge hc

def mix (x y : Word t) : Word t := fun i => xor (x i) (y i)

theorem mix_right (x : Word t) : Function.Injective (mix x) := by
  intro y z he
  funext i
  have h : xor (x i) (y i) = xor (x i) (z i) := congrFun he i
  cases hx : x i <;> simp [hx] at h <;> exact h

theorem mix_left (x : Word t) : Function.Injective (fun y => mix y x) := by
  intro y z he
  funext i
  have h : xor (y i) (x i) = xor (z i) (x i) := congrFun he i
  cases hx : x i <;> simp [hx] at h <;> exact h

def move (x y : TupleOf n t) : TupleOf n t := fun i => mix (x i) (y i)

theorem cover_rate (G : IndexCodingInstance n) (ht : 0 < t) (hm : 0 < m)
    (h : 2^(n*t) * (2^(n*t) - alpha G t)^m < (2^(n*t))^m) :
    indexCodingBroadcastRate G ≤ log2 m / t := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨f,hf⟩ := translate_cover (move (n := n) (t := t))
    (fun x _ _ e => funext fun i => mix_right _ (congrFun e i))
    (maximumSet G (Word t)) m (by rw [tuple_card]; exact h)
  choose c hc using hf
  have hs : Separates G c := by
    intro i x y he hv
    have hx := hc x
    rw [he] at hx
    apply mix_left (f (c y) i)
    exact maximum_stable G (Word t) i _ hx _ (hc y)
      (fun j hj => congrArg (fun z => mix z (f (c y) j)) (hv j hj))
  simpa using hs.rate ht

open Lean in
run_cmd do
  for n in #[``translate_cover, ``mix, ``mix_right, ``mix_left, ``move, ``cover_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
