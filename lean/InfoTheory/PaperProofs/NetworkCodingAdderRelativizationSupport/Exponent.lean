import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Scale
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Subcode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
open Filter Real
open scoped Topology

variable {k : ℕ} {D : MultiSourceDAG V (k+1)} {r R E : ℝ}

def Exponent (N : MultiSourceDAG V K) (R E : ℝ) :=
  WithLoss (Free (N := N)) R (fun t => (2:ℝ)^(-((t:ℝ)*E)))

theorem expurgate (h : Exponent D R E) (hr : 0 ≤ r) (hR : r < R) (hE : (k:ℝ)*r < E) :
    Exact (Free (N := D)) r := by
  refine ⟨hr,?_⟩
  filter_upwards [h.2,double_messages hr hR,exponent_budget hr hE] with t ht hn he
  obtain ⟨e,_,S,hd,hs⟩ := ht
  have hm := msg_pos t R
  letI : NeZero (messages t R) := ⟨hm.ne'⟩
  have hl : (Sᶜ.card : ℝ) ≤ (2:ℝ)^(-((t:ℝ)*E))*(messages t R : ℝ)^(k+1) :=
    (div_le_iff₀ (by positivity)).mp hs
  have hc : 2*(Sᶜ.card*(messages t r)^k) ≤ (messages t R)^k*messages t R := by
    rw [← pow_succ]
    exact count_budget (by rw [Nat.cast_pow]; exact hl) he
  obtain ⟨T,ht,hT⟩ := symmetric_box S (by omega) hc (le_refl _) (by omega)
  obtain ⟨f,_,hf⟩ := subcode hd T ht hT
  exact ⟨restrict e f,trivial,hf⟩

theorem Exact.exponent {N : MultiSourceDAG V K} (h : Exact (Free (N := N)) R) (E : ℝ) :
    Exponent N R E := by
  refine ⟨h.1,?_⟩
  filter_upwards [h.2] with t ht
  obtain ⟨e,he,hd⟩ := ht
  refine ⟨e,he,univ,hd,?_⟩
  simp only [loss,compl_univ,card_empty,Nat.cast_zero,zero_div]
  positivity

open Lean in
run_cmd do
  for n in #[``Exponent, ``expurgate, ``Exact.exponent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
