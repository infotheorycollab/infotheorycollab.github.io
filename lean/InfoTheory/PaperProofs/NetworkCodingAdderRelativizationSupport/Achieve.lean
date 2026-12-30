import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Explicit
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Transit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

open Filter Real

theorem square_fits (t : ℕ) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) :
    messages t r ^ 2 ≤ 2^t := by
  have h := pow_le_pow_left₀ (by positivity) (msg_le t hr) 2
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
  have e : (t:ℝ)*r*((2:ℕ):ℝ) ≤ t := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) t)]
  have k := h.trans (rpow_le_rpow_of_exponent_le (by norm_num) e)
  rw [rpow_natCast] at k
  exact_mod_cast k

theorem random_count (α β : Type) [Fintype α] [Fintype β] (t : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ (f : α → Bits t) (g : β → Bits t) (S : Finset (α × β)), Resolves f g S ∧
      ((Fintype.card (α × β) - S.card : ℕ) : ℝ) ≤
      Fintype.card (α × β) * estimate t (Fintype.card α) (Fintype.card β) γ := by
  obtain ⟨f,g,S,h,k⟩ := random_book α β t hγ
  rw [card_compl] at k
  exact ⟨f,g,S,h,k⟩

theorem Implements.random {F : Frame D} {r : ℝ} (hr : 0 ≤ r) (hu : r < 1/2)
    (h : Implements F cap (messages t r) t) :
    ∃ e : Encoder D (messages t r) cap, F.prescribed e t ∧
      ∃ S, Decodes e S ∧ loss S ≤ target t r := by
  let m := messages t r
  obtain ⟨f,g,S,hs,he⟩ := random_count (Fin m × Fin m) (Fin m) t
    (show 0 ≤ gap r by unfold gap; linarith)
  obtain ⟨a,ha,U,hd,hc⟩ := h.transfer hs
  refine ⟨a,ha,U,hd,le_trans ?_ (estimate_bound t hr)⟩
  have hm := msg_pos t r
  rw [loss,hc,div_le_iff₀ (by positivity),mul_comm,card_compl]
  simpa only [Triple,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_succ,pow_zero,one_mul,
    mul_assoc] using he

theorem Frame.vanishes (F : Frame D) {r : ℝ} (hr : 0 ≤ r) (hu : r < 1/2)
    (h : ∀ t, Implements F (units V t) (messages t r) t) :
    Vanishing (N := D) (fun {t _} e => F.prescribed e t) r := by
  intro ε he
  refine ⟨hr,?_⟩
  filter_upwards [(target_limit hu).eventually (gt_mem_nhds he)] with t ht
  obtain ⟨a,ha,S,hd,hl⟩ := (h t).random hr hu
  exact ⟨a,ha,S,hd,hl.trans (le_of_lt ht)⟩

open Lean in
run_cmd do
  for n in #[``square_fits, ``random_count, ``Implements.random, ``Frame.vanishes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
