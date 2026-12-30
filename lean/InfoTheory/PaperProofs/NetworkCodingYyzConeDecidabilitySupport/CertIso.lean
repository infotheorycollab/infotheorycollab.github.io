import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecMain
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertIso
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertRec
open scoped Classical
variable {V K W L t M : ℕ} {D : MultiSourceDAG V K} {E : MultiSourceDAG W L}

/-- Vertices and messages can be renamed independently. Only the forward
arcs enter the operational definition. -/
structure Iso (D : MultiSourceDAG V K) (E : MultiSourceDAG W L) where
  vertex : Fin V ≃ Fin W
  message : Fin K ≃ Fin L
  link : ∀ u v, (u.val < v.val ∧ D.adj u v = true) ↔
    ((vertex u).val < (vertex v).val ∧ E.adj (vertex u) (vertex v) = true)
  origin : ∀ k, E.src (message k) = vertex (D.src k)
  request : ∀ v k, D.dem v k = true ↔ E.dem (vertex v) (message k) = true

namespace Iso
variable (h : Iso D E)

def symm (h : Iso D E) : Iso E D where
  vertex := h.vertex.symm
  message := h.message.symm
  link u v := by simpa using (h.link (h.vertex.symm u) (h.vertex.symm v)).symm
  origin k := by simpa using (congrArg h.vertex.symm (h.origin (h.message.symm k))).symm
  request v k := by simpa using (h.request (h.vertex.symm v) (h.message.symm k)).symm

include h in
theorem nonlocal_iff : Nonlocal D ↔ Nonlocal E := by
  constructor
  · rintro ⟨v,i,hv,hi⟩
    exact ⟨h.vertex v,h.message i,(h.request v i).mp hv,by simpa [h.origin] using hi⟩
  rintro ⟨v,i,hv,hi⟩
  exact ⟨h.symm.vertex v,h.symm.message i,(h.symm.request v i).mp hv,
    by simpa [h.symm.origin] using hi⟩

include h in
lemma colocated (hc : ∀ i j, D.src i = D.src j) : ∀ i j, E.src i = E.src j := by
  intro i j
  obtain ⟨a,rfl⟩ := h.message.surjective i
  obtain ⟨b,rfl⟩ := h.message.surjective j
  rw [h.origin,h.origin,hc a b]

abbrev Decoder (V K t M : ℕ) := Fin V → Fin K → (Fin V → Fin (2^t)) → Msg K M → Fin M

def push (h : Iso D E) (F : Edge V K t M) : Edge W L t M :=
  fun m u v => F (m ∘ h.message) (h.vertex.symm u) (h.vertex.symm v)

def read (h : Iso D E) (d : Decoder V K t M) : Decoder W L t M :=
  fun v i x m => d (h.vertex.symm v) (h.message.symm i) (x ∘ h.vertex) (m ∘ h.message)

lemma origin_at (v : Fin W) (i : Fin K) (hi : D.src i = h.vertex.symm v) :
    E.src (h.message i) = v := by rw [h.origin,hi,Equiv.apply_symm_apply]

lemma push_valid (F : Edge V K t M) (hf : valid D F) : valid E (h.push F) := by
  constructor
  · intro m u v he
    exact hf.1 _ _ _ (fun e => he (by simpa using (h.link _ _).mp e))
  intro m n u hi hs v
  apply hf.2
  · intro w; simpa [push] using hi (h.vertex w)
  exact fun k hk => hs _ (h.origin_at u k hk)

include h in
lemma error_le (F : Edge V K t M) (d : Decoder V K t M) :
    (Finset.univ.filter (fun m : Msg L M => ∃ v i, E.dem v i = true ∧
      h.read d v i (fun w => h.push F m w v) m ≠ m i)).card ≤
    (Finset.univ.filter (fun m : Msg K M => ∃ v i, D.dem v i = true ∧
      d v i (fun w => F m w v) m ≠ m i)).card := by
  apply Finset.card_le_card_of_injOn (fun m : Msg L M => m ∘ h.message)
  · intro m hm
    obtain ⟨v,i,hv,hi⟩ := (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.vertex.symm v,h.message.symm i,
      (h.symm.request v i).mp hv,?_⟩
    simpa [read,push,Function.comp_def] using hi
  intro m _ n _ he
  funext i
  obtain ⟨k,rfl⟩ := h.message.surjective i
  exact congrFun he k

include h in
theorem code {R ε : ℝ} (hc : CodeAt D R ε t) : CodeAt E R ε t := by
  obtain ⟨F,d,ha,hb,hd,he⟩ := hc
  have hv := h.push_valid F ⟨ha,hb⟩
  refine ⟨h.push F,h.read d,hv.1,hv.2,?_,?_⟩
  · intro v i x m n hs
    exact hd _ _ _ _ _ fun k hk => hs _ (h.origin_at _ _ hk)
  have hk : K = L := by simpa using Fintype.card_congr h.message
  have hden (a : ℕ) : ((a^L:ℕ):ℝ) = ((a^K:ℕ):ℝ) := by rw [hk]
  dsimp only
  rw [hden]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (h.error_le F d)) (by positivity)).trans he

include h in
theorem achievable {R : ℝ} (hR : IsAsympAchievable D R) : IsAsympAchievable E R := by
  refine ⟨hR.1,fun ε he => ?_⟩
  obtain ⟨N,hN,hc⟩ := hR.2 ε he
  exact ⟨N,hN,fun t ht => h.code (hc t ht)⟩

include h in
theorem capacity : dagAsympCapacity D = dagAsympCapacity E := by
  unfold dagAsympCapacity
  apply congrArg sSup
  ext r
  exact ⟨h.achievable,h.symm.achievable⟩
end Iso

open Lean in
run_cmd do
  for n in #[``Iso, ``Iso.symm, ``Iso.nonlocal_iff, ``Iso.colocated, ``Iso.Decoder, ``Iso.push, ``Iso.read, ``Iso.origin_at, ``Iso.push_valid, ``Iso.error_le, ``Iso.code, ``Iso.achievable, ``Iso.capacity] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertIso
end
