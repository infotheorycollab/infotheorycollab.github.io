import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedDual

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {m : ℕ} {p a b ε : ℝ}

lemma nonzero_dual {A : BitSubspace m} (hr : rank A < m) : ∃ w : bitDual A, w ≠ 0 := by
  have h : bitDual A ≠ ⊥ := by
    intro he
    have hc := bitDual_dim A
    rw [he,finrank_bot] at hc
    exact (Nat.sub_pos_of_lt hr).ne hc
  obtain ⟨w,hw,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨⟨w,hw⟩,fun hh => hn (congrArg Subtype.val hh)⟩

lemma invert_length (ha : 0 < a) (hb : b ∈ Ioo (0:ℝ) 1) (hm : 0 < m)
    (he : ε ∈ Ioc (0:ℝ) (a^2)) (h : a*b^m/m ≤ ε) :
    (1/(2*(1-log b)))*log (1/ε) ≤ m := by
  have hm' : (0:ℝ) < m := by positivity
  have hb' := hb.1
  have hε := he.1
  have h₁ := log_le_log (show 0 < a*b^m/m by positivity) h
  rw [log_div (by positivity) hm'.ne',log_mul ha.ne' (by positivity),log_pow] at h₁
  have h₂ := log_le_log hε he.2
  rw [log_pow] at h₂
  norm_num at h₂
  have hd : 0 < 2*(1-log b) := by linarith [log_neg hb.1 hb.2]
  rw [one_div ε,log_inv,div_mul_eq_mul_div,div_le_iff₀ hd]
  linarith [log_le_sub_one_of_pos hm']

theorem length_barrier (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧
      ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ {m : ℕ} (A : BitSubspace m),
        rank A < m → c p - capacity A p ≤ ε → K*log (1/ε) ≤ m := by
  obtain ⟨a,b,ha,hb,hg⟩ := dual_gap hp
  refine ⟨1/(2*(1-log b)),a^2,one_div_pos.mpr ?_,by positivity,?_⟩
  · linarith [log_neg hb.1 hb.2]
  intro ε hε m A hr he
  obtain ⟨w,hw⟩ := nonzero_dual hr
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hr
  apply invert_length ha hb hm hε
  refine le_trans ?_ ((hg A hm w hw).trans he)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.1.le hb.2.le (bitWeight_le w.1)) ha.le)
    (Nat.cast_nonneg _)

open Lean in
run_cmd do
  for n in #[``nonzero_dual, ``invert_length, ``length_barrier] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
