import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Representation
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Rates
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {cap : Edge V} {e : Encoder N M cap}

open Filter

theorem majority (hM : 0 < M) {S : Finset (Msg K M)} (h : loss S < 1/2) :
    Fintype.card (Msg K M) < 2*S.card := by
  have hc : (Fintype.card (Msg K M) : ℝ) = (M:ℝ)^K := by simp [Msg,Fintype.card_fun]
  unfold loss at h
  rw [div_lt_iff₀ (by positivity),← hc] at h
  have he : (S.card : ℝ) + Sᶜ.card = Fintype.card (Msg K M) := by
    exact_mod_cast card_add_card_compl S
  have ht : (Fintype.card (Msg K M) : ℝ) < 2*S.card := by linarith
  exact_mod_cast ht

def Groups : Policy N := fun a => GroupCode a
def Uniforms : Policy N := fun a => Quasi a

theorem quasi_rates {P : Policy N}
    (hp : ∀ {t M : ℕ} (e : Encoder N M (units V t)), P e → Quasi e) :
    Vanishing P = Exact P := by
  funext R
  apply propext
  refine ⟨fun h => ?_,Exact.vanishes⟩
  have ht := h (1/4) (by norm_num)
  refine ⟨ht.1,?_⟩
  filter_upwards [ht.2] with t h
  obtain ⟨e,he,S,hd,hs⟩ := h
  exact ⟨e,he,quasi_exact (hp e he) hd
    (majority (by unfold messages; omega) (hs.trans_lt (by norm_num)))⟩

theorem capacity_dichotomy (N : MultiSourceDAG V K) :
    capacity (Vanishing (Groups (N := N))) = capacity (Exact (Groups (N := N))) ∧
    capacity (Exact (Groups (N := N))) ≤ capacity (Vanishing (Uniforms (N := N))) ∧
    capacity (Vanishing (Uniforms (N := N))) = capacity (Exact (Uniforms (N := N))) ∧
    capacity (Exact (Uniforms (N := N))) ≤ capacity (Exact (Free (N := N))) := by
  rw [quasi_rates (P := Groups) (fun _ h => group_quasi h),
    quasi_rates (P := Uniforms) (fun _ h => h)]
  exact ⟨rfl,capacity_mono (fun _ h => Exact.mono (fun _ x => group_quasi x) h),
    rfl,capacity_mono (fun _ h => Exact.mono (fun _ _ => trivial) h)⟩

open Lean in
run_cmd do
  for n in #[``majority, ``Groups, ``Uniforms, ``quasi_rates, ``capacity_dichotomy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
