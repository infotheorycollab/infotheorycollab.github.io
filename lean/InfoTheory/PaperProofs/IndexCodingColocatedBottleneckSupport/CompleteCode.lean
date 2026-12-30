import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Chunks
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ForwardDecode
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.FiniteRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Pipe
variable {n t M : ℕ} (G : IndexCodingInstance n) (p q : ℕ)

open Chunks
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability

def fromPackets (a : (Fin n → Fin M) → Fin p → Fin (2^t))
    (b : Fin n → (Fin n → Fin M) → Fin q → Fin (2^t)) : DataMap n p q t M :=
  fun x l => match l with
    | ⟨none,k⟩ => a x k
    | ⟨some j,k⟩ => b j x k

theorem usePackets {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B]
    (hg : ∀ i j, i ≠ j → G.sideInfo i j) (hM : 0 < M) (e : Split n M A B)
    (ha : Fintype.card A ≤ (2^t)^p) (hb : M*Fintype.card B ≤ (2^t)^q) :
    Exact (dag G p q) t M := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Fin p → Fin (2^t)) by simpa using ha)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin M × B) ≤ Fintype.card (Fin q → Fin (2^t)) by simpa using hb)
  apply realize G p q (fromPackets p q (fun x => a (rest e x))
    (fun j x => b (packet e j x))) hM
  rintro ⟨(_|_),i⟩ x y h
  · have hh : packet e i x = packet e i y := b.injective (funext fun k => h (some i) rfl k)
    exact congrArg Prod.fst hh
  exact recover e i x y (a.injective (funext fun k => h none trivial k))
    fun j hj => b.injective (funext fun k => h (some j) (hg i j hj) k)

theorem bits_eq (hn : 0 < n) (hp : p ≤ q) :
    bits n p q + (q-p) = n*q ∧ bits n p q = p+(n-1)*q := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold bits
  simp only [Nat.add_sub_cancel_left,Nat.succ_sub_one,Nat.succ_eq_add_one]
  constructor <;> ring

theorem complete_lower (hg : ∀ i j, i ≠ j → G.sideInfo i j) (hn : 0 < n) (hp : p ≤ q) :
    ((p:ℝ) + (↑(n-1:ℕ):ℝ)*q)/n ≤ dagZeroErrorCapacity (dag G p q) := by
  obtain ⟨h1,h2⟩ := bits_eq (n := n) p q hn hp
  obtain ⟨e⟩ := split_exists n p q
  have hx : Exact (dag G p q) n (2^bits n p q) := by
    apply usePackets G p q hg (Nat.two_pow_pos _) e
    · simp [pow_mul]
    rw [Fintype.card_fin,← pow_add,h1,pow_mul]
  refine finite_rate_le (nonlocal_demand G p q hn) ⟨n,_,hn,Nat.two_pow_pos _,hx,?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,log2_two_pow,h2,Nat.cast_add,Nat.cast_mul]
end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.fromPackets, ``Pipe.usePackets, ``Pipe.bits_eq, ``Pipe.complete_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
