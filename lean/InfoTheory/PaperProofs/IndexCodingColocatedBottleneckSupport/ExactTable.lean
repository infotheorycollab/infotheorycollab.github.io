import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ExactPack
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecBridge
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
variable {V K t M b k m : ℕ} {N : MultiSourceDAG V K}
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
open InfoTheory.PaperProofs.StrictLinearIipUndecidability

def determines (N : MultiSourceDAG V K) (F : Edge V K t M) :=
  ∀ v i, N.dem v i = true → ∀ x y, view N F v x = view N F v y → x i = y i

theorem exact_iff (hM : 0 < M) :
    Exact N t M ↔ ∃ F : Edge V K t M, valid N F ∧ determines N F := by
  constructor
  · rintro ⟨F,D,ha,hb,hl,hc⟩
    refine ⟨F,⟨ha,hb⟩,fun v i hd x y h => ?_⟩
    rw [view,view,Prod.mk.injEq] at h
    rw [← hc x v i hd,← hc y v i hd,h.1]
    exact hl v i _ x y fun k hk => by simpa [restrictMsg,hk] using congrFun h.2 k
  rintro ⟨F,⟨ha,hb⟩,hc⟩
  letI : NeZero M := ⟨hM.ne'⟩
  refine ⟨F,fun v i a x => Function.invFun (view N F v) (a,restrictMsg N v x) i,
    ha,hb,?_,?_⟩
  · intro v i a x y h
    have he : restrictMsg N v x = restrictMsg N v y := by
      funext k
      by_cases hk : N.src k = v
      · simp [restrictMsg,hk,h k hk]
      simp [restrictMsg,hk]
    simp only [he]
  intro x v i hd
  exact hc v i hd _ x (Function.invFun_eq ⟨x,rfl⟩)

def decodes (d : Data) :=
  ∀ v < vertices d.1, ∀ k < sources d.1, demand d.1 v k →
    ∀ i < count d, ∀ j < count d, atVertex d i j v → same d i j k

theorem table_decodes {d : Data} {e : Rows d ≃ Messages d} {F : Encoder d}
    (h : Interprets d e F) : decodes d ↔ determines (net d.1) F := by
  constructor
  · intro a v k hd x y hv
    obtain ⟨j,rfl⟩ := e.surjective x
    obtain ⟨i,rfl⟩ := e.surjective y
    exact (h.same_iff i j k).mp (a v v.isLt k k.isLt (of_decide_eq_true hd)
      i i.isLt j j.isLt ((h.view_iff i j v).mpr hv))
  intro a v hv k hk hd i hi j hj ha
  exact (h.same_iff ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩).mpr
    (a ⟨v,hv⟩ ⟨k,hk⟩ (decide_eq_true hd) _ _ ((h.view_iff _ _ ⟨v,hv⟩).mp ha))

def exactTable (d : Data) := distinct d ∧ (sparse d ∧ localRule d) ∧ decodes d

theorem table_sound {d : Data} (h : exactTable d) :
    Exact (net d.1) (block d) (alphabet d) := by
  obtain ⟨e,F,hi⟩ := interpretable h.1
  exact (exact_iff (Nat.succ_pos _)).mpr
    ⟨F,hi.valid_iff.mp h.2.1,(table_decodes hi).mp h.2.2⟩

open Lean in
run_cmd do
  for n in #[``determines, ``exact_iff, ``decodes, ``table_decodes, ``exactTable, ``table_sound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
