import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.FitBlocks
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

open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability

theorem repeat_coloring {b k m : ℕ} {f : TupleOf n b → Fin m} (hf : Separates G f)
    (hm : M ≤ (2^b)^k) :
    ∃ F : (Fin n → Fin M) → Fin k → Fin m, Separates G F := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin M) ≤ Fintype.card (Fin k → Word b) by simpa [Word] using hm)
  refine ⟨fun x j => f (fun i => e (x i) j),?_⟩
  intro i x y he hs
  apply e.injective
  funext j
  exact hf i _ _ (congrFun he j) fun l hl => congrArg (fun z => e z j) (hs l hl)

theorem achieve (hn : 0 < n) {R : ℝ} (hr : 0 < R)
    (hl : R < min (q:ℝ) (p / indexCodingBroadcastRate G)) :
    IsZeroErrorAchievable (dag G p q) R := by
  have hb : 0 < indexCodingBroadcastRate G := lt_of_lt_of_le zero_lt_one (one_le_beta G hn)
  have hi : indexCodingBroadcastRate G < p/R := by
    rw [lt_div_iff₀ hr,mul_comm]
    exact (lt_div_iff₀ hb).mp (lt_min_iff.mp hl).2
  obtain ⟨b,m,hb',hm,hs,f,hf⟩ := find_separator G hi
  obtain ⟨L,hL,hh⟩ := blocks hr hb' hm hs
  refine ⟨hr.le,L,hL,fun t ht => ?_⟩
  obtain ⟨k,hk,hc⟩ := hh t ht
  obtain ⟨F,hF⟩ := repeat_coloring G hf hk
  have hq : msgCount t R ≤ (2^t)^q := by
    rw [← pow_mul]
    apply msg_upper hr.le
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (lt_min_iff.mp hl).1.le (by positivity)
  exact from_coloring G p q hF (msg_pos t R) hq (by simpa using hc)

theorem lower (hn : 0 < n) :
    min (q:ℝ) (p / indexCodingBroadcastRate G) ≤ dagZeroErrorCapacity (dag G p q) := by
  have hd := nonlocal_demand G p q hn
  by_contra! h
  obtain ⟨R,hr,hl⟩ := exists_between h
  have hn' := (well_posed _ hd).2.2.1.trans_lt hr
  exact hr.not_ge (le_csSup (zero_bdd hd) (achieve G p q hn hn' hl))
end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.repeat_coloring, ``Pipe.achieve, ``Pipe.lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
