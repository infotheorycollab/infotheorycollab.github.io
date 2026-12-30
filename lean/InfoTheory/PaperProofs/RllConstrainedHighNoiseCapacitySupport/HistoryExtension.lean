import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MarkovCapacity

/-! A conditional law verified on every finite past holds for the
full history. This is the bridge to the two-sided Markov definition. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory MeasurableSpace Filter
noncomputable section

lemma history_le (a : ℤ) : historySigma a ≤ (inferInstance : MeasurableSpace Paths) :=
  (show Measurable (fun x : Paths => fun j : ℕ => x (a-j)) from
    Measurable.of_eval (fun _ => measurable_pi_apply _)).comap_le

lemma recent_le_history (a : ℤ) (n : ℕ) : recentSigma a n ≤ historySigma a := by
  exact comap_le_comap_of_eq_comp (fun z : ℕ → Bool => fun j : Fin n => z j.val)
    (Measurable.of_eval fun _ => measurable_pi_apply _) rfl

lemma recent_mono (a : ℤ) {n k : ℕ} (h : n ≤ k) : recentSigma a n ≤ recentSigma a k := by
  exact comap_le_comap_of_eq_comp (fun z : Fin k → Bool => fun j : Fin n => z (Fin.castLE h j))
    (measurable_of_countable _) rfl

def finitePasts (a : ℤ) : Set (Set Paths) :=
  {s | ∃ n : ℕ, MeasurableSet[recentSigma a (n+1)] s}

lemma finitePasts_inter (a : ℤ) : IsPiSystem (finitePasts a) := by
  rintro s ⟨n,hn⟩ t ⟨k,hk⟩ _
  rcases le_total n k with h|h
  · exact ⟨k,MeasurableSet.inter (recent_mono a (Nat.succ_le_succ h) _ hn) hk⟩
  exact ⟨n,MeasurableSet.inter hn (recent_mono a (Nat.succ_le_succ h) _ hk)⟩

lemma finitePasts_generate (a : ℤ) : historySigma a = generateFrom (finitePasts a) := by
  apply le_antisymm
  · apply Measurable.comap_le
    letI : MeasurableSpace Paths := generateFrom (finitePasts a)
    apply Measurable.of_eval
    intro j s hs
    apply measurableSet_generateFrom
    refine ⟨j,?_⟩
    exact ⟨(fun z : Fin (j+1) → Bool => z (Fin.last j)) ⁻¹' s,
      (measurable_pi_apply _) hs,rfl⟩
  apply generateFrom_le
  rintro s ⟨n,hn⟩
  exact recent_le_history a _ _ hn

lemma finite_history_integral {μ : Measure Paths} {f g : Paths → ℝ}
    (a : ℤ) (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ (n : ℕ) (s : Set Paths), MeasurableSet[recentSigma a (n+1)] s →
      (∫ x in s, f x ∂μ) = ∫ x in s, g x ∂μ) :
    ∀ s : Set Paths, MeasurableSet[historySigma a] s →
      (∫ x in s, f x ∂μ) = ∫ x in s, g x ∂μ := by
  have h0 : (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by
    simpa using h 0 Set.univ MeasurableSet.univ
  refine MeasurableSpace.induction_on_inter (C := fun s _ =>
    (∫ x in s, f x ∂μ) = ∫ x in s, g x ∂μ) (finitePasts_generate a) (finitePasts_inter a)
      (by simp) ?_ ?_ ?_
  · rintro s ⟨n,hn⟩
    exact h n s hn
  · intro s hs ih
    rw [setIntegral_compl (history_le a s hs) hf,setIntegral_compl (history_le a s hs) hg,h0,ih]
  intro s hd hs ih
  have hm : ∀ n, MeasurableSet (s n) := fun n => history_le a _ (hs n)
  rw [integral_iUnion hm hd hf.integrableOn,integral_iUnion hm hd hg.integrableOn]
  exact tsum_congr ih

end
run_cmd do
  for result in #[``history_le, ``recent_le_history, ``recent_mono, ``finitePasts_inter,
      ``finitePasts_generate, ``finite_history_integral] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
