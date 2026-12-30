import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.ApproxRatio
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Limits
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology
variable {s : Bool} {V W : ℕ → ℝ}

theorem typical_achievable (s : Bool) {v : ℝ} (h : opposite s < v) :
    ∃ w, Achieves s v w := by
  obtain ⟨P,hp,hd,hv⟩ := approx_ratio s h
  obtain ⟨w,hw⟩ := exists_gt (max 0 (fullCost P s / increment s P))
  obtain ⟨hw₀,hw'⟩ := max_lt_iff.mp hw
  refine ⟨w,integer_rates hp s hd ((opposite_nonneg s).trans_lt h) hw₀ hv ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ hd).mp hw'

theorem full_exists (s : Bool) : (fullRatios s).Nonempty := by
  obtain ⟨P,hp,hd,_⟩ := approx_ratio s (lt_add_one _)
  exact ⟨_,P,hp,hd,rfl⟩

theorem full_achievable (s : Bool) {w : ℝ} (h : fullExponent s < w) :
    ∃ v, Achieves s v w := by
  obtain ⟨x,⟨P,hp,hd,rfl⟩,he⟩ := exists_lt_of_csInf_lt (full_exists s) h
  have hw₀ := (div_nonneg (full_nonneg hp s) hd.le).trans_lt he
  obtain ⟨v,hv⟩ := exists_gt (max 0 (increment (!s) P / increment s P))
  obtain ⟨hv₀,hv'⟩ := max_lt_iff.mp hv
  refine ⟨v,integer_rates hp s hd hv₀ hw₀ ?_ ?_⟩
  · rw [mul_comm]; exact (div_lt_iff₀ hd).mp hv'
  rw [mul_comm]; exact (div_lt_iff₀ hd).mp he

theorem typical_optimum (s : Bool) :
    ∃ T : Typical s, T.inside ∧ ShortSequence T.toQuasi ∧
      Tendsto T.exponent atTop (𝓝 (1 + opposite s)) := by
  choose w hw using fun k => typical_achievable s (lt_add_of_pos_right _ (tol_pos k))
  obtain ⟨X⟩ := picks hw
  exact ⟨X.run,X.inside,X.short,X.exponent_limit (fun _ => rfl) rfl⟩

theorem full_optimum (s : Bool) :
    ∃ T : Quasi s, ShortSequence T ∧ Tendsto T.sizeRate atTop (𝓝 (1 + fullExponent s)) := by
  choose v hv using fun k => full_achievable s (lt_add_of_pos_right _ (tol_pos k))
  obtain ⟨X⟩ := picks hv
  exact ⟨X.run.toQuasi,X.short,X.full_limit (fun _ => rfl) rfl⟩

open Lean in
run_cmd do
  for n in #[``typical_achievable, ``full_exists, ``full_achievable, ``typical_optimum, ``full_optimum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
