import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseMass

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {Ω α β γ : Type} [Fintype Ω] [Nonempty Ω] [Fintype β]

/-- Any decoder distribution depending only on u has likelihood ratio of
mean at most one against the true conditional law on its observed support. -/
lemma ratio_bound (u : Ω → α) (X : Ω → β) (q : Ω → β → ℝ)
    (hc : ∀ x w, u x = u w → q x = q w) (hp : ∀ w b, 0 ≤ q w b)
    (hs : ∀ w, ∑ b, q w b ≤ 1) :
    av (fun w => exp (z u X w) * q w (X w)) ≤ 1 := by
  let f := fun w x => q x (X w) / size (pair u X) w
  have he (w : Ω) : exp (z u X w)*q w (X w) = ∑ x ∈ cell u w, f w x := by
    have h (x : Ω) (hx : x ∈ cell u w) : f w x = q w (X w)/size (pair u X) w := by
      unfold f; rw [hc x w (mem_cell.mp hx)]
    rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,
      z,exp_sub,exp_log (size_pos _ _),exp_log (size_pos _ _)]
    unfold size; ring
  have he' : (∑ w, ∑ x ∈ cell u w, f w x) = ∑ x, ∑ w ∈ cell u x, f w x := by
    simp only [cell,Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by simp [eq_comm]
  unfold av
  simp_rw [he]
  rw [he',div_le_iff₀ (by positivity),one_mul]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun w _ =>
    (row_mass u X (q w) (hp w) w).trans (hs w))
  simpa [f] using hh

lemma refined_ratio (u : Ω → α) (v : Ω → γ) (X : Ω → β) (h : refines v u) :
    av (fun w => exp (z v X w - z u X w)) ≤ 1 := by
  have hh := ratio_bound v X (mass u X) (fun x w e => mass_const _ _ (h x w e))
    (mass_nonneg _ _) (fun w => (mass_total _ _ w).le)
  simpa only [mass_real,← exp_add,sub_eq_add_neg] using hh

lemma positive_log {g : Ω → ℝ} (h : av (fun w => exp (g w)) ≤ 1) :
    av (fun w => max (g w) 0) ≤ 1 :=
  (av_mono (fun w => max_le (by linarith [add_one_le_exp (g w)])
    (exp_pos (g w)).le)).trans h

lemma condition_reduces (u : Ω → α) (v : Ω → γ) (X : Ω → β) (h : refines v u) :
    av (z v X) ≤ av (z u X) := by
  have hh := (av_mono (fun w => add_one_le_exp (z v X w-z u X w))).trans
    (refined_ratio u v X h)
  rw [av_add,av_const,av_sub] at hh
  linarith


open Lean in
run_cmd do
  for n in #[``ratio_bound, ``refined_ratio, ``positive_log, ``condition_reduces] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
