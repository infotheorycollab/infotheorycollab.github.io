import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Adder
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {t : ℕ} {α β : Type} {u v : ℝ}

def rate (t M : ℕ) := logb 2 M / (t:ℝ)

theorem rate_power (ht : 0 < t) {M : ℕ} (hM : 0 < M) :
    (2:ℝ)^(rate t M*t) = M := by
  rw [rate,div_mul_cancel₀ _ (by positivity)]
  exact rpow_logb (by norm_num) (by norm_num) (by positivity)

theorem power_order (ht : 0 < t) (h : (2:ℝ)^(u*t) ≤ 2^(v*t)) : u ≤ v := by
  by_contra! he
  exact h.not_gt (rpow_lt_rpow_of_exponent_lt (by norm_num)
    (mul_lt_mul_of_pos_right he (by positivity)))

theorem rectangle_bound (external : AKKN) (ht : 0 < t)
    {f : α → Bits t} {g : β → Bits t} {S : Finset (α × β)}
    (h : Resolves f g S) {A : Finset α} {B : Finset β} (hs : A ×ˢ B ⊆ S)
    (hu : u ≤ 1) (ha : (2:ℝ)^(u*t) ≤ A.card) (hb : (2:ℝ)^(v*t) ≤ B.card) :
    v ≤ 0.4228 + √(1-u) := by
  have hp : 0 < A.card := by exact_mod_cast (show (0:ℝ) < A.card from lt_of_lt_of_le (by positivity) ha)
  have hq : 0 < B.card := by exact_mod_cast (show (0:ℝ) < B.card from lt_of_lt_of_le (by positivity) hb)
  have hx := card_pos.mp hp
  have hy := card_pos.mp hq
  obtain ⟨hf,hg,hd⟩ := rectangle_images h hx hy hs
  have hk := rate_power ht hq
  refine (power_order (v := rate t B.card) ht (by rw [hk]; exact hb)).trans ?_
  apply external t ht _ _ (hx.image f) (hy.image g) hd _ _ (sub_nonneg.mpr hu)
  · rwa [hf,sub_sub_cancel]
  rw [hg,hk]

open Lean in
run_cmd do
  for n in #[``rate, ``rate_power, ``power_order, ``rectangle_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
