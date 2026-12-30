import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.FaceCode

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Problems.TwoObserverDmcCapacity
namespace FaceCode
variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (C : FaceCode G n)
  (ν : ProbDist G)

def rate := log2 C.M / n
def first := log2 C.K / n
def second := log2 C.L / n
def spill := cinfo (C.law ν) noise C.v C.x / n
def reach := info (C.law ν) C.v C.b / n
def direct := info (C.law ν) C.x C.v / n
def lower := C.rate - 1/n - C.error ν * C.rate

lemma balance : C.reach ν = C.spill ν + C.direct ν := by
  rw [reach,spill,direct,output_identity (C.state ν),add_div,add_comm]

lemma hidden_bound : C.lower ν + C.spill ν ≤ C.second := by
  have hv : H (C.law ν) C.v ≤ log2 C.L := by
    simpa only [H,Fintype.card_fin] using shannonEntropy_le_log2_card ((C.law ν).map C.v)
  have h := (single_shot _ _ _ _ _ (C.state ν).hidden).trans hv
  rw [lower,rate,spill,second,← mul_div_assoc,← sub_div,← sub_div,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [C.delivered ν,info_nonnegative (C.law ν) C.u C.v]

def facts (R c L : ℝ) : Fin 8 → ℝ :=
  ![H (C.law ν) C.b / n - L, H (C.law ν) C.u / n - R,
    info (C.law ν) C.u C.d / n, C.direct ν - c,
    cinfo (C.law ν) C.x C.d C.v / n, given (C.law ν) C.x C.v / n - R,
    info (C.law ν) C.u C.v / n, given (C.law ν) C.u (pair C.x C.v) / n]

lemma estimates (hn : 0 < n) {R e : ℝ}
    (hu : C.first ≤ R+e)
    (hx : C.rate ≤ log2 (Fintype.card G)-shannonEntropy ν+R+e)
    (hr : log2 (Fintype.card G)-shannonEntropy ν+R-e ≤ C.lower ν) :
    (∀ i, |C.facts ν R (log2 (Fintype.card G)-shannonEntropy ν)
      (log2 (Fintype.card G)) i| ≤ 3*e) ∧
    R-e ≤ given (C.law ν) C.v C.b/n := by
  let W := log2 (Fintype.card G)
  let P := C.law ν
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hb := H_word (G:=G) (n:=n) P C.b
  have hk : H P C.u ≤ log2 C.K := by
    simpa only [H,Fintype.card_fin] using shannonEntropy_le_log2_card (P.map C.u)
  have hz : H P noise = n*shannonEntropy ν := by
    unfold P law
    rw [noise_entropy,shannonEntropy_iidDist]
  rw [first,div_le_iff₀ h] at hu
  rw [rate,div_le_iff₀ h] at hx
  rw [lower,rate,← mul_div_assoc,← sub_div,← sub_div,le_div_iff₀ h] at hr
  have hh := finite_rigidity (C.state ν) (R:=n*R) (e:=n*e) hb
    (hk.trans (by linarith)) ((C.source_bound ν).trans (by rw [hz];linarith))
    ((show _ ≤ log2 C.M - 1 - C.error ν*log2 C.M by rw [hz];linarith).trans (C.delivered ν))
  rw [hz] at hh
  obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆,q₇,q₈,q₉,q₁₀,q₁₁,_⟩ := hh
  have he : 0 ≤ n*e := by linarith only [q₄,q₅]
  refine ⟨fun i => ?_,(le_div_iff₀ h).mpr (by linarith)⟩
  have h₃ := info_nonnegative P C.u C.d
  have h₆ := cinfo_nonnegative P C.x C.d C.v
  have h₉ := info_nonnegative P C.u C.v
  have h₁₀ := given_nonneg P C.u (pair C.x C.v)
  fin_cases i <;> simp [facts,direct,abs_le] <;>
    constructor <;> field_simp <;> linarith

end FaceCode

open Lean in
run_cmd do
  for n in #[``FaceCode.estimates, ``FaceCode.hidden_bound, ``FaceCode.balance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
