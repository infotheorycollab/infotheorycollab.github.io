import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PosteriorAggregate

/-! Transfer of any strict maximal-error margin over the critical exponent
to an upper bound on ordinary off-diagonal pair energy. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
namespace Posterior
open Real Spectrum Set Filter Topology
variable {p H E B L a t : ℝ} {n M : ℕ}

theorem decisive (hH : H < E) (ha : a+H < E) (ht : t < 0) (hb : B < E) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, E*(exp (n*(a+H-E))+exp (n*t))+
      L*(exp (n*(H-E))+(exp (n*(a+H-E))+exp (n*t))) < E-1/n-B := by
  have he {r : ℝ} (hr : r < 0) :
      Tendsto (fun n : ℕ => exp (n*r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hr)
  have hu := (he (sub_neg.mpr ha)).add (he ht)
  have hv := (hu.const_mul E).add (((he (sub_neg.mpr hH)).add hu).const_mul L)
  have hw := ((tendsto_const_nhds (x:=E)).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)))).sub_const B
  exact hv.eventually_lt hw (by linarith)

theorem margin_transfer (hp : 0 < p ∧ p < 1/2) (hH : H < E)
    (hb : bernCost (criticalBias p) p < E) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → ∀ (C : Fin M → Word n) (dec : Word n → Fin M),
      (∀ i, (∑ y, if dec y ≠ i then wordKernel p (C i) y else 0) ≤ exp (-(n:ℝ)*E)) →
      energy p C < M*exp (-(n:ℝ)*H) := by
  let a := (E-H)/2
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨t,ht,ht'⟩ := slack_pos p ha
  let L := slope (criticalBias p)
  let B := bernCost (criticalBias p) p
  have hp' : 0 < p ∧ p < 1 := ⟨hp.1,by linarith [hp.2]⟩
  have hL : 0 ≤ L := by
    obtain ⟨hx,hy⟩ := (critical_bias_slope hp).1
    have hr := ratio_lower ⟨hx,hy⟩
    have h₁ : 0 < 1-2*criticalBias p := by linarith
    have h₂ : 0 < 1-criticalBias p := by linarith
    have h₃ : 0 < gvSlope (criticalBias p) := by linarith
    unfold L slope
    positivity
  have hE : 0 < E := lt_of_le_of_lt (bern_nonneg
    ⟨(critical_parameters hp).1.le,(critical_parameters hp).2.1.le⟩ hp') hb
  filter_upwards [decisive hH (show a+H<E by dsimp [a];linarith) ht' hb L,
    eventually_gt_atTop 0] with n hn hn'
  intro M hM C dec hc
  by_contra! hs
  let S := energy p C
  let W := ∑ y, winner p C y (dec y)
  let D := ∑ y, errorAt p C y (dec y)
  let u := exp (n*(H-E))
  let v := exp (n*(a+H-E))+exp (n*tailCost p t a)
  have hS : 0 < S := lt_of_lt_of_le (by positivity) hs
  have hd : D ≤ S*u := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hc i
    rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    refine hh.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs (exp_pos _).le))
    unfold u
    rw [mul_assoc,← exp_add]
    congr 2
    ring
  have hw : W ≤ S*v := by
    refine (winner_bound hp' ht a C dec).trans ?_
    have hh := mul_le_mul_of_nonneg_left hd (exp_pos (n*a)).le
    have he : exp (n*a)*(S*u) = S*exp (n*(a+H-E)) := by
      unfold u
      rw [mul_left_comm,← exp_add]
      congr 2
      ring
    rw [he] at hh
    unfold v
    rw [mul_add]
    exact add_le_add hh le_rfl
  have h₀ := aggregate (T:=n*E) hp C dec (by simpa only [neg_mul] using hc)
  have hn₀ : 0 < (n:ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hw (mul_pos hn₀ hE).le
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hd hw) hn₀.le) hL
  have h₃ := mul_lt_mul_of_pos_left hn (mul_pos hn₀ hS)
  change S*(n*E-1-n*B) ≤ n*E*W+L*(n*(D+W)) at h₀
  change (n:ℝ)*S*(E*v+L*(u+v)) < n*S*(E-1/n-B) at h₃
  have hv : (n:ℝ)*S*(1/n) = S := by field_simp
  linarith only [h₀,h₁,h₂,h₃,hv]

end Posterior
end
open Lean Elab Command Posterior in
run_cmd do
  for result in #[``decisive,``margin_transfer] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
