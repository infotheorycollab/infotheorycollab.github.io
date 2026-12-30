import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Dimensions

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Nested
variable (F : Type) [Field F] [Fintype F]

lemma exp_log {a : ℝ} (ha : 0 < a) : (2:ℝ) ^ log2 a = a := by
  change (2:ℝ) ^ Real.logb 2 a = a
  exact Real.rpow_logb zero_lt_two (by norm_num) ha

lemma log_field_pos : 0 < log2 (Fintype.card F) := by
  have hh : 1 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card
  exact div_pos (Real.log_pos hh) (Real.log_pos one_lt_two)

lemma card_field (k : ℕ) : (Fintype.card (Fin k → F) : ℝ) =
    2 ^ ((k:ℝ)*log2 (Fintype.card F)) := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm (k:ℝ),
    Real.rpow_mul zero_lt_two.le,exp_log (by positivity),Real.rpow_natCast]

lemma card_check (k l : ℕ) : (Fintype.card ((Fin k → F) × (Fin l → F)) : ℝ) =
    2 ^ (((k+l:ℕ):ℝ)*log2 (Fintype.card F)) := by
  rw [Fintype.card_prod,Nat.cast_mul,card_field,card_field,
    ← Real.rpow_add zero_lt_two,Nat.cast_add,add_mul]

lemma flat {k n : ℕ} {u δ p : ℝ} (hp : 0 ≤ p)
    (hk : k = 0 ∨ k*log2 (Fintype.card F) ≤ n*(u-2*δ))
    (hf : p ≤ 2 ^ (-(n:ℝ)*(u-δ))) :
    p * (Fintype.card (Fin k → F) - 1 : ℝ) ≤ 2 ^ (-(n:ℝ)*δ) := by
  rcases hk with h|h
  · subst k
    simp
    positivity
  rw [card_field]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hp) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hf (by positivity)) ?_
  rw [← Real.rpow_add zero_lt_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

lemma pack {k l n : ℕ} {f δ s : ℝ}
    (hk : n*(f+2*δ) ≤ (k+l:ℕ)*log2 (Fintype.card F))
    (hs : s ≤ 2 ^ ((n:ℝ)*(f+δ))) :
    s / Fintype.card ((Fin k → F) × (Fin l → F)) ≤ 2 ^ (-(n:ℝ)*δ) := by
  rw [card_check,div_le_iff₀ (by positivity),← Real.rpow_add zero_lt_two]
  exact hs.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))

lemma eventual_small {a δ η : ℝ} (hd : 0 < δ) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, a ≤ n*δ ∧ (2:ℝ)^(-(n:ℝ)*δ) ≤ η := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max a (-log2 η)/δ)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h := (div_le_iff₀ hd).mp (hm.le.trans (Nat.cast_le.mpr hn))
  refine ⟨(le_max_left _ _).trans h,?_⟩
  have hl := (le_max_right _ _).trans h
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two
    (show -(n:ℝ)*δ ≤ log2 η by linarith)).trans_eq (exp_log he)
end Nested

open Lean in
run_cmd do
  for n in #[``Nested.card_check, ``Nested.flat, ``Nested.pack, ``Nested.eventual_small] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
