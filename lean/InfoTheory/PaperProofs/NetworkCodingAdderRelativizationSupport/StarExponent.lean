import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Sources
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Reliability
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.FloorRates
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Root
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

open Filter Real
open scoped Topology

theorem Frame.reliable (F : Frame D) (hp : F.prescribed e t) (hs : F.separate e)
    (hm : 0 < M) {S : Finset (Msg 3 M)} (hd : Decodes e S) {d : ℕ} (hb : Sᶜ.card ≤ d) :
    Reliable t (M^2) M d := by
  obtain ⟨f,g,h⟩ := F.resolves hp hs hm hd
  let w : Fin M × Fin M ≃ Fin (M^2) := Fintype.equivFinOfCardEq (by simp [pow_two])
  let z := (tuple M).trans (w.prodCongr (Equiv.refl (Fin M)))
  refine ⟨by positivity,hm,f ∘ w.symm,g,S.image z,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    change addWord (f (w.symm (w ((tuple M) a).1))) (g ((tuple M) a).2) =
      addWord (f (w.symm (w ((tuple M) b).1))) (g ((tuple M) b).2) at he
    rw [w.symm_apply_apply,w.symm_apply_apply] at he
    exact congrArg z ((tuple M).injective (h _ (mem_image_of_mem _ ha)
      _ (mem_image_of_mem _ hb') he))
  rw [card_compl,card_image_of_injective _ z.injective,← Fintype.card_congr z,← card_compl]
  exact hb

theorem star_exponent (external : AKKN) {r E : ℝ} {δ : ℕ → ℝ} (hr : r ≤ 1/2)
    (hd : Tendsto (fun t : ℕ => δ t / t) atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, ∃ a : Encoder star (messages t r) (units 6 t),
      six.prescribed a t ∧ ∃ S, Decodes a S ∧ loss S ≤ (2:ℝ)^(-E*t+δ t)) :
    min r E ≤ 0.4228 + √(1-2*r) := by
  let m := fun t => messages t r
  let d := fun t : ℕ => ⌊(2:ℝ)^(-E*t+δ t)*(((m t ^ 2 : ℕ):ℝ)*m t)⌋₊
  apply ceiling_one (D := d) external _ (floor_square_lower r) (floor_lower r) _ (by linarith)
  · filter_upwards [h] with t ht
    obtain ⟨a,ha,S,hs,he⟩ := ht
    have hm := msg_pos t r
    apply six.reliable ha (six_separate a) hm hs
    apply Nat.le_floor
    rw [loss,div_le_iff₀ (by positivity)] at he
    rw [Nat.cast_pow,← pow_succ]
    exact he
  apply decay_of_error hd
  exact Eventually.of_forall fun _ => Nat.floor_le (by positivity)

open Lean in
run_cmd do
  for n in #[``Frame.reliable, ``star_exponent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
