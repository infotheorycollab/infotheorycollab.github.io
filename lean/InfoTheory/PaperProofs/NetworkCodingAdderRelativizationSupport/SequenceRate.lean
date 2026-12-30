import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.SequenceBudget
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.SelectorRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {K M n L : ℕ} {q : ℝ}

open Real
variable {ε : ℝ}

open Filter
variable {r R : ℝ}

theorem length_linear (K : ℕ) (he : 0 < ε) (hu : ε < 1) (hr : 0 ≤ R) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ, 1 ≤ t → (seqLength K (messages t R) ε : ℝ) ≤ a*t := by
  have hd : 0 < log (1/ε) := by rw [one_div,log_inv]; exact neg_pos.mpr (log_neg he hu)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(K:ℝ)^2 * (R*log 2) / log (1/ε) + 1,by positivity,?_⟩
  intro t ht
  have hm : 1 ≤ (messages t R : ℝ) := by exact_mod_cast (msg_pos t R : 1 ≤ _)
  have hb := log_le_log (by linarith) (msg_le t hr)
  rw [log_rpow (by norm_num)] at hb
  have hn := log_nonneg hm
  rw [seqLength,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (K:ℝ)^2 * log (messages t R) / log (1/ε) + 1 :=
      add_le_add (Nat.floor_le (by positivity)) le_rfl
    _ ≤ (K:ℝ)^2 * ((t:ℝ)*R*log 2) / log (1/ε) + t :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
        hd.le) (by exact_mod_cast ht)
    _ = _ := by ring

theorem size_eventual (hk : 0 < K) (he : 0 < ε) (hu : ε < 1) (hr : 0 ≤ r) (h : r < R) :
    ∀ᶠ t : ℕ in atTop, messages t r ≤ seqSize K (messages t R) ε := by
  obtain ⟨a,ha,ha'⟩ := length_linear K he hu (hr.trans h.le)
  have hd : 0 < 1-ε := sub_pos.mpr hu
  have hp : 0 < (1-ε)/(K:ℝ) := by positivity
  filter_upwards [linear_budget ha hr h,linear_budget (inv_pos.mpr hp) hr h,
    eventually_ge_atTop 1] with t hl hb ht
  apply le_min
  · have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    rw [mul_assoc,← div_eq_inv_mul,div_le_iff₀ hp,mul_comm _ ((1-ε)/(K:ℝ))] at hb
    exact (Nat.cast_le (α := ℝ)).mp ((le_mul_of_one_le_left (by positivity) ht').trans
      (hb.trans (Nat.le_ceil _)))
  · apply (Nat.le_div_iff_mul_le (show 0 < seqLength K (messages t R) ε from Nat.succ_pos _)).mpr
    rw [mul_comm]
    exact_mod_cast (mul_le_mul_of_nonneg_right (ha' t ht) (Nat.cast_nonneg (messages t r))).trans hl

open Lean in
run_cmd do
  for n in #[``length_linear, ``size_eventual] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
