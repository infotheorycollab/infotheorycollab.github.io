import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PosteriorTransfer

/-! Reduction to an ordinary binary pair-energy bound, without extra control
of the multiplicity of any output shell. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
namespace Posterior
open Real Set Filter Topology InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
variable {p R B : ℝ} {n M : ℕ}

theorem select_half (hM : 2 ≤ M) (hB : 0 < B)
    (f : Fin M → ℝ) (hf : ∀ i, 0 ≤ f i) (h : ∑ i, f i < M*(B/2)) :
    ∃ e : Fin (M/2) ↪ Fin M, ∀ i, f (e i) ≤ B := by
  classical
  let S := Finset.univ.filter fun i => B < f i
  have hh : (S.card:ℝ)*B < M*(B/2) := calc
    _ = ∑ _i ∈ S, B := by simp
    _ ≤ ∑ i ∈ S, f i := Finset.sum_le_sum fun i hi => ((Finset.mem_filter.mp hi).2).le
    _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i
    _ < _ := h
  have hs : 2*S.card < M := by
    have hl : 2*(S.card:ℝ) < M := lt_of_mul_lt_mul_right (by linarith only [hh]) hB.le
    exact_mod_cast hl
  have ht : Fintype.card (Fin (M/2)) ≤ Fintype.card ↥(Sᶜ : Finset (Fin M)) := by
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ht
  refine ⟨e.trans (Function.Embedding.subtype _),fun i => ?_⟩
  simpa [S] using (e i).property

theorem from_maximal (hp : 0 < p ∧ p < 1/2) (hm : 2 ≤ M) (hB : 0 < B)
    (h : ∀ (C : Fin (M/2) → Word n) (dec : Word n → Fin (M/2)),
      ¬ ∀ i, (∑ y, if dec y ≠ i then wordKernel p (C i) y else 0) ≤ B) :
    B/2 ≤ noisyMinError p (1/2) n M := by
  classical
  have hM : 0 < M := by omega
  rw [noisyMinError_half hM hp.1.le (by linarith [hp.2])]
  apply le_csInf
  · exact ⟨_,fun _ _ _ => false,fun _ => false,fun _ => ⟨0,hM⟩,rfl⟩
  rintro _ ⟨enc,z,dec,rfl⟩
  let C : Fin M → Word n := fun i t => enc t i (prefixOf z t)
  let f := fun i => ∑ y, if dec y ≠ i then wordKernel p (C i) y else 0
  have hw (i y) : 0 ≤ wordKernel p (C i) y := word_nonneg ⟨hp.1.le,by linarith [hp.2]⟩ _ _
  have hf (i) : 0 ≤ f i := Finset.sum_nonneg fun y _ => by split; exact hw _ _; exact le_rfl
  rw [avgErrorProb,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  change M*(B/2) ≤ ∑ i, f i
  by_contra! hh
  obtain ⟨e,he⟩ := select_half hm hB f hf hh
  haveI : Nonempty (Fin (M/2)) := ⟨⟨0,by omega⟩⟩
  let d := fun y => Function.invFun e (dec y)
  apply h (C ∘ e) d
  intro i
  refine le_trans ?_ (he i)
  unfold f
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : dec y = e i
  · have hd : d y = i := by rw [show d y = Function.invFun e (dec y) by rfl,h,
      Function.leftInverse_invFun e.injective i]
    simp [hd,h]
  simp only [ne_eq,h,not_false_eq_true,↓reduceIte,Function.comp_apply]
  split
  · exact le_rfl
  exact hw _ _

def energyLower (p R B : ℝ) : Prop :=
  ∀ H : ℝ, B < H → ∀ᶠ n in atTop, ∀ C : Fin (rateMessages R n / 2) → Word n,
    ((rateMessages R n / 2 : ℕ):ℝ)*exp (-(n:ℝ)*H) ≤ energy p C

theorem exponent_of_energy (hp : 0 < p ∧ p < 1/2) (hR : 0 < R)
    (hb : bernCost (criticalBias p) p ≤ B) (h : energyLower p R B) :
    upperExponent p (1/2) (rateMessages R) ≤ B := by
  by_contra! ht
  obtain ⟨E,hE,hE'⟩ := exists_between ht
  obtain ⟨H,hH,hH'⟩ := exists_between hE
  have hm := eventually_rate_two hR
  have hw := (closed_bounded hp (by norm_num : 0 ≤ (1:ℝ)/2 ∧ (1:ℝ)/2 ≤ 1/2) hm).1
  have hv : Tendsto (fun n : ℕ => E+log 2/n) atTop (𝓝 E) := by
    simpa using (tendsto_const_nhds (x:=E)).add
      ((tendsto_const_nhds (x:=log 2)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply hE'.not_ge
  refine (limsup_le_limsup ?_ hw.isCoboundedUnder_le hv.isBoundedUnder_le).trans_eq hv.limsup_eq
  filter_upwards [hm,eventually_gt_atTop 0,h H hH,
    margin_transfer hp hH' (hb.trans_lt hE)] with n hn hn' hu hd
  have hl := from_maximal (n:=n) hp hn (exp_pos (-(n:ℝ)*E)) (fun C dec hg =>
    (hu C).not_gt (hd _ (by omega) C dec hg))
  have h₁ := log_le_log (by positivity) hl
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at h₁
  have hn₀ : 0 < (n:ℝ) := by positivity
  change blockExponent p (1/2) n (rateMessages R n) ≤ E+log 2/n
  rw [blockExponent,div_le_iff₀ hn₀,add_mul,div_mul_cancel₀ _ hn₀.ne']
  linarith only [h₁]

theorem threshold_of_energy (hp : 0 < p ∧ p < 1/2)
    (hR : R ∈ Ico (burnashevRate p) (criticalRate p))
    (h : energyLower p (burnashevRate p) (randomIntercept p-burnashevRate p)) :
    ∃ q ∈ Ioc (0:ℝ) (1/2), identificationInfo p q (shellDistance p) = R-expurgatedRate p ∧
      q ≤ strictThreshold p R ∧ strictThreshold p R ≤ 1/2 ∧
      (R = expurgatedRate p → strictThreshold p R = 1/2) := by
  apply threshold_from_endpoint hp hR
  apply exponent_of_energy hp (burnashev_positive hp) _ h
  rw [critical_intercept hp]
  linarith only [burnashev_subcritical hp]

end Posterior
end
open Lean Elab Command Posterior in
run_cmd do
  for result in #[``select_half,``from_maximal,``exponent_of_energy,``threshold_of_energy] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
