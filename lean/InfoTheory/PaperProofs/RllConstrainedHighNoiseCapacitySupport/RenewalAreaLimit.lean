import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRiemann

/-! Uniform perturbations of the triangular renewal profile have
the same limiting area, including the actual signed lag sequence. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {L : ι → ℕ} {F : ℝ → ℝ} {J : ℝ}

lemma renewal_area_limit (hF : ShortProfile F J) (n : ℕ)
    (hl : Tendsto L l atTop) (v : ι → ℕ → ℝ) {e : ι → ℝ}
    (he : Tendsto e l (𝓝 0))
    (hv : ∀ᶠ i in l, ∀ k, |v i k-profileAt n (L i) k| ≤ e i) :
    Tendsto (fun i => (∑ j ∈ range (2*L i), F (v i (j+1)))/(L i:ℝ)) l
      (𝓝 (renewalJ F (n+1))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hF.cont.continuousOn : ContinuousOn F (Icc (-1:ℝ) 2))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hc (ε/4) (by positivity)
  filter_upwards [hv,he.eventually (gt_mem_nhds hδ),
    he.eventually (gt_mem_nhds zero_lt_one),hl.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop.comp hl).eventually (eventually_gt_atTop (2/ε))]
      with i hvi hd hu hp ht
  have hli : (0:ℝ) < L i := by exact_mod_cast hp
  have ht' : (2:ℝ)/ε < L i := ht
  have hh (k : ℕ) : |F (v i k)-F (profileAt n (L i) k)| ≤ ε/4 := by
    obtain ⟨h0,h1⟩ := profileAt_mem n (L i) k
    have hb := abs_le.mp (hvi k)
    have hv' : v i k ∈ Icc (-1:ℝ) 2 := by constructor <;> linarith
    have ha : profileAt n (L i) k ∈ Icc (-1:ℝ) 2 := by constructor <;> linarith
    simpa only [Real.dist_eq] using (h _ hv' _ ha
      (by rw [Real.dist_eq]; exact (hvi k).trans_lt hd)).le
  rw [Real.dist_eq,div_sub' hli.ne',abs_div,abs_of_pos hli,div_lt_iff₀ hli]
  have hs := abs_sub_le (∑ j ∈ range (2*L i), F (v i (j+1)))
    (∑ j ∈ range (2*L i), F (profileAt n (L i) (j+1)))
    ((L i:ℝ)*renewalJ F (n+1))
  apply hs.trans_lt
  refine lt_of_le_of_lt (b := (∑ _j ∈ range (2*L i), ε/4) + 1)
    (add_le_add ?_ (renewal_riemann hF n (L i) hp)) ?_
  · rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun j _ => hh (j+1))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith [(div_lt_iff₀ hε).mp ht']

lemma renewal_delta_zero (n : ℕ) (hl : Tendsto L l atTop) :
    Tendsto (fun i => renewalDelta n (L i)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 2*((n:ℝ)+1+7))).div_atTop (tendsto_natCast_atTop_atTop.comp hl)) ?_ ?_
  · filter_upwards with i
    rw [renewalDelta]
    exact div_nonneg (by positivity) (Blocks.mean_pos _).le
  filter_upwards [hl.eventually (eventually_ge_atTop 1)] with i hi
  exact (renewal_delta_le n hi).2.2

theorem renewal_lag_limit (hF : ShortProfile F J) (n : ℕ)
    (hl : Tendsto L l atTop) :
    Tendsto (fun i => (∑ j ∈ range (2*L i), F ((renewalSource n (L i)).r (j+1)))/(L i:ℝ)) l
      (𝓝 (renewalJ F (n+1))) := by
  have he : Tendsto (fun i => 2*renewalDelta n (L i)+9/(L i:ℝ)) l (𝓝 0) := by
    simpa using ((renewal_delta_zero n hl).const_mul 2).add
      ((tendsto_const_nhds (x := (9:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hl))
  refine renewal_area_limit hF n hl (fun i => (renewalSource n (L i)).r) he ?_
  filter_upwards [hl.eventually (eventually_ge_atTop 1)] with i hi
  exact fun k => renewal_profile_corr n hi k

end
run_cmd do
  for result in #[``renewal_area_limit, ``renewal_delta_zero, ``renewal_lag_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
