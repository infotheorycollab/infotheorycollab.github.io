import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ZeroError
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Pack
import Mathlib.Algebra.Group.Fin.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
variable {V K t M b k m : ℕ} {N : MultiSourceDAG V K}

def Exact (N : MultiSourceDAG V K) (b M : ℕ) : Prop :=
  ∃ (e : (Fin K → Fin M) → Fin V → Fin V → Fin (2^b))
    (d : Fin V → Fin K → (Fin V → Fin (2^b)) → (Fin K → Fin M) → Fin M),
    (∀ x u v, ¬ (u.val < v.val ∧ N.adj u v = true) → (e x u v).val = 0) ∧
    (∀ x y u, (∀ w, e x w u = e y w u) →
      (∀ i, N.src i = u → x i = y i) → ∀ v, e x u v = e y u v) ∧
    (∀ v i a x y, (∀ j, N.src j = v → x j = y j) → d v i a x = d v i a y) ∧
    ∀ x v i, N.dem v i = true → d v i (fun w => e x w v) x = x i

theorem Exact.repeat_code (h : Exact N b M) (hM : 0 < M) (hm : 0 < m)
    (ht : b*k ≤ t) (hs : m ≤ M^k) : Exact N t m := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨e,d,hd,hc,hl,hx⟩ := h
  let C : Scaling.Code N := ⟨fun _ => Fin M,fun _ => inferInstance,
    fun _ => inferInstance,2^b,Nat.two_pow_pos b,e,hd,hc,d,hl⟩
  have hg : C.b^k ≤ 2^t := by
    change (2^b)^k ≤ 2^t
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ht
  obtain ⟨g,hg⟩ := C.edge_pack hg
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Fin k → Fin M) by simpa using hs)
  let F : ∀ i, Fin m ↪ (Fin k → C.A i) := fun _ => f
  refine ⟨C.pack F g,C.unpack F g,C.pack_dead F g hg,C.pack_causal F g,
    C.unpack_local F g,fun x => C.unpack_correct F g x ?_⟩
  rintro j ⟨v,i,hvi,hne⟩
  exact hne (hx _ v i hvi)

open Lean in
run_cmd do
  for n in #[``Exact, ``Exact.repeat_code] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
