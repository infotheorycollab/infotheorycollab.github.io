import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferSingle
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferPentagon
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassAContinuity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


open ClassA

variable (A : DMC X Y) (B : DMC X Z)

def relaxed (a b s : ℝ) : Set ℝ := {e | ∃ l : Layer X,
  b-e ≤ l.info B ∧ a+b-e ≤ l.info B + l.avg A ∧ s-e ≤ A.mutualInfo l.mix}

theorem closed_relaxed (a b s : ℝ) : IsClosed (relaxed A B a b s) := by
  let S : Set (ℝ × SmallLayer X) := {p | b-p.1 ≤ (layer p.2).info B ∧
    a+b-p.1 ≤ (layer p.2).info B + (layer p.2).avg A ∧
    s-p.1 ≤ A.mutualInfo (layer p.2).mix}
  have eq : relaxed A B a b s = Prod.fst '' S := by
    ext e
    constructor
    · rintro ⟨l,h₁,h₂,h₃⟩
      obtain ⟨s,hm,ha,hb⟩ := compress_layer A B l
      refine ⟨(e,s),?_,rfl⟩
      simpa only [S,mem_setOf_eq,Layer.info,hm,ha,hb] using And.intro h₁ (And.intro h₂ h₃)
    · rintro ⟨⟨e,s⟩,h,rfl⟩
      exact ⟨layer s,h⟩
  rw [eq]
  apply isClosedMap_fst_of_compactSpace
  have hi : Continuous (fun p : ℝ × SmallLayer X => (layer p.2).info B) :=
    (layer_info_cont B).comp continuous_snd
  exact (isClosed_le (continuous_const.sub continuous_fst) hi).inter
    ((isClosed_le (continuous_const.sub continuous_fst)
      (hi.add ((layer_avg_cont A).comp continuous_snd))).inter
      (isClosed_le (continuous_const.sub continuous_fst) ((layer_mi_cont A).comp continuous_snd)))

theorem layer_limit [Nonempty X] {a b s : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ l : Layer (Fin n → X),
      n*(b-ε) ≤ l.info (B.power n) ∧
      n*(a-2*ε) ≤ l.avg (A.power n) ∧
      n*(s-3*ε) ≤ (A.power n).mutualInfo l.mix) : ∃ l : Layer X, b ≤ l.info B ∧ a+b ≤ l.info B + l.avg A ∧ s ≤ A.mutualInfo l.mix := by
  have hlim : (0:ℝ) ∈ relaxed A B a b s := by
    apply (closed_relaxed A B a b s).mem_of_tendsto
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _))
    filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    obtain ⟨n,hn,l,hw,hp,hs⟩ := h (e/3) (by positivity)
    obtain ⟨u,uw,up,us⟩ := single A B n l
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    refine ⟨u,?_,?_,?_⟩
    · change b-e ≤ _
      apply le_of_mul_le_mul_left _ hn'
      linarith only [hw,uw,mul_pos hn' he]
    · change a+b-e ≤ _
      apply le_of_mul_le_mul_left _ hn'
      linarith only [hw,hp,up]
    · change s-e ≤ _
      apply le_of_mul_le_mul_left _ hn'
      linarith only [hs,us]
  obtain ⟨l,hw,hp,hs⟩ := hlim
  simp only [sub_zero] at hw hp hs
  exact ⟨l,hw,hp,hs⟩

theorem pair_limit [Nonempty X] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ l : Layer (Fin n → X),
      n*(b-ε) ≤ l.info (B.power n) ∧
      n*(a-2*ε) ≤ l.avg (A.power n) ∧
      n*(a+b-3*ε) ≤ (A.power n).mutualInfo l.mix) : (a,b) ∈ pairRegion A B := by
  obtain ⟨l,hw,hp,hs⟩ := layer_limit A B (a:=a) (b:=b) (s:=a+b) h
  exact pentagon A B ha hb l hw hp hs

open Lean in
run_cmd do
  for n in #[``relaxed, ``closed_relaxed, ``layer_limit, ``pair_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
