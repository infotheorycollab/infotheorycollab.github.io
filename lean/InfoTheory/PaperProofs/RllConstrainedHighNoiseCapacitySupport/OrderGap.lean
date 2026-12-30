import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.OrderPenalty

/-! Uniform passage from the Markov loss bound to an operational
capacity difference using the common error in Theorem 1. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

def OrderGap (F : ℝ → ℝ) (J q c t₀ : ℝ) : Prop :=
  ∀ {B : Type} [Fintype B] (W : DMC Bool B), StationaryReduction W →
    ∀ (t C : ℝ), 0 < t → t ≤ t₀ →
    C-constrainedCapacity W ≤ profileC J*t^(5/3:ℝ)+4507*t^(11/6:ℝ) →
    (∀ S R, RateLimit W S R → PairWitness S F t (C-R)) →
    ∀ m : ℕ, (m:ℝ) ≤ q*idealLength J t →
      c*t^(5/3:ℝ) ≤ constrainedCapacity W-markovCapacity W m

lemma upper_remainder {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (ht' : t ≤ (1/6:ℝ)^6) (hu : t ≤ (c/4507)^6) :
    4507*t^(11/6:ℝ) ≤ c*t^(5/3:ℝ) := by
  obtain ⟨r,hr,_,he,h10,h11⟩ := sixth_scale ht ht'
  have h : r ≤ c/4507 :=
    (pow_le_pow_iff_left₀ hr.le (by positivity : 0 ≤ c/4507)
      (by decide : 6 ≠ 0)).mp (he.symm.trans_le hu)
  rw [h10,h11]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r^10)]

theorem order_gap {F : ℝ → ℝ} {J q : ℝ} (hF : StableProfile F J)
    (hq : 0 ≤ q) (hu : q < 1) :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ t₀ ≤ (1/6:ℝ)^6 ∧ OrderGap F J q c t₀ := by
  obtain ⟨ε,hε,hp⟩ := order_penalty hF hq hu
  have hj : 0 < J := by linarith [hF.lower]
  let c := profileC J*ε/2
  have hc : 0 < c := by unfold c profileC; positivity
  refine ⟨c,min ((1/6:ℝ)^6) (min ε ((c/4507)^6)),hc,by positivity,min_le_left _ _,?_⟩
  intro B inst W hw t C ht ht' hcap hpair m hm
  obtain ⟨h1,h2⟩ := le_min_iff.mp ht'
  obtain ⟨h3,h4⟩ := le_min_iff.mp h2
  have h := markov_loss_bound W hw hp ht h3 hm hpair
  have hr := upper_remainder ht hc h1 h4
  unfold c at hr ⊢
  linarith only [hr,h,hcap]

end
run_cmd do
  for result in #[``upper_remainder, ``order_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
