import Mathlib.Algebra.Group.Fin.Basic
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupGadgetAchieve
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GadgetIC

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace Gadget
open InfoTheory.Problems.NetworkCodingCapacityDecidability
variable {n : ℕ} [NeZero n] (w : Label n → ℕ) (hw : ∀ l, 0 < w l) {t m : ℕ}

def partIso (m : ℕ) (l : Label n) :
    (ic w hw).Part m (number n l) ≃ (Fin (w l) → Fin m) := by
  unfold IC.Part
  simp only [ic,Equiv.symm_apply_apply]
  exact Equiv.refl _

def readPart (x : (ic w hw).Block m) (l : Label n) :=
  partIso w hw m l ((ic w hw).slice m x (number n l))

def sources (x : (ic w hw).Block m) : Msg w m := fun A => readPart w hw x (src A)

variable {w}
abbrev Embeds (w : Label n → ℕ) (t m : ℕ) :=
  ∀ j, (Fin (w (sig j)) → Fin m) ↪ Payload w t j

def masked (F : Code n w t m) (E : Embeds w t m) (x : (ic w hw).Block m)
    (j : Sig n) := E j (readPart w hw x (sig j)) - F.signal (sources w hw x) j

theorem masked_correct (F : Code n w t m) (E : Embeds w t m)
    (x y : (ic w hw).Block m) (hm : masked hw F E x = masked hw F E y)
    {l : Label n} {A : Finset (Label n)} (h : want l A)
    (hs : ∀ i ∈ A, readPart w hw x i = readPart w hw y i) :
    readPart w hw x l = readPart w hw y l := by
  have he (j) : readPart w hw x (sig j) = readPart w hw y (sig j) ↔
      F.signal (sources w hw x) j = F.signal (sources w hw y) j := by
    have hj := congrFun hm j
    unfold masked at hj
    constructor
    · intro e
      rw [e] at hj
      simpa using congrArg (fun z => E j (readPart w hw y (sig j)) - z) hj
    intro e
    rw [e] at hj
    apply (E j).injective
    simpa using congrArg (fun z => z + F.signal (sources w hw y) j) hj
  have hv : ∀ i ∈ A, value F.signal (sources w hw x) i = value F.signal (sources w hw y) i := by
    intro i hi
    cases i with
    | inl a => exact hs _ hi
    | inr j => exact (he j).mp (hs _ hi)
  cases h with
  | all j =>
    have e : sources w hw x = sources w hw y :=
      funext fun a => hs (src a) (mem_image_of_mem _ (mem_univ _))
    exact (he j).mpr (by rw [e])
  | localMap j => exact (he j).mpr (F.localRule j _ _ hv)
  | request p => exact F.decode p _ _ hv

lemma signal_packet (w : Label n → ℕ) (t : ℕ) :
    Nonempty ((∀ j, Payload w t j) ↪ (Fin (bandwidth w) → IC.Word t)) := by
  apply IC.bits_embed
  rw [bits_pi,IC.bits_fun,IC.bits_word]
  simp only [Payload,IC.bits_fun,IC.bits_word,bandwidth,Nat.cast_sum,sum_mul]
  exact le_rfl

lemma to_packed [NeZero m] (F : Code n w t m) (ht : bits (Fin m) ≤ t) :
    Nonempty ((ic w hw).Packed 1 t m) := by
  have e (k : ℕ) : Nonempty ((Fin k → Fin m) ↪ (Fin k → IC.Word t)) := by
    apply IC.bits_embed
    rw [IC.bits_fun,IC.bits_fun,IC.bits_word]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
  have hs (i) : Nonempty ((ic w hw).Part m i ↪ (Fin ((ic w hw).w i * 1) → IC.Word t)) := by
    rw [mul_one]
    exact e _
  let E : Embeds w t m := fun j => Classical.choice (e _)
  obtain ⟨g⟩ := signal_packet w t
  refine ⟨⟨fun i => Classical.choice (hs i),fun x => g (masked hw F E x),?_⟩⟩
  rintro ⟨i,S⟩ hd x y hxy ha
  obtain ⟨l,A,h,rfl,rfl⟩ := (request_iff w hw _).mp hd
  apply (partIso w hw m l).injective
  exact masked_correct hw F E x y (g.injective hxy) h fun z hz =>
    congrArg (partIso w hw m z) (ha _ (mem_image_of_mem _ hz))

theorem ic_achievable {R : ℝ} (hR : 0 ≤ R) (hr : R ≤ 1)
    (h : ∀ᶠ t : ℕ in atTop, Nonempty (Code n w t (IC.count t R))) :
    IsZeroErrorAchievable ((ic w hw).dag 1) R := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨hR,N+1,Nat.succ_pos _,?_⟩
  intro t ht
  obtain ⟨F⟩ := hN t (by omega)
  letI : NeZero (IC.count t R) := ⟨(lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)).ne'⟩
  have hh := (IC.bits_count t hR).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hr)
  obtain ⟨P⟩ := to_packed hw F hh
  exact ⟨P.flow,P.output,P.disabled,P.local_rule,fun _ _ _ _ _ _ => rfl,P.correct⟩

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.ic_achievable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
