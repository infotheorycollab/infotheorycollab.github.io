import InfoTheory.PaperProofs.StationarySecretKeySupport.Packing
import InfoTheory.PaperProofs.StationarySecretKeySupport.Refresh

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! Independent repetitions at any strict entropy margin. -/
open Filter Topology Classical
variable {Ω A W Y I : Type} [Fintype Ω] [Fintype A] [Fintype W] [Fintype Y]

theorem ratio_small {s t : ℝ} (h : s < t) :
    Tendsto (fun k : ℕ => scale s ^ k / scale t ^ k) atTop (𝓝 0) := by
  simp_rw [← div_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos (scale_pos _) (scale_pos _)).le
    ((div_lt_one (scale_pos _)).mpr (scale_lt h))

theorem eventual_error [Nonempty A] (p : ProbDist Ω) (a : Ω → A) (y : Ω → Y)
    {d s t δ : ℝ} (hy : HC p a y < d) (hds : d < s) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      (∑ g, (randomLabel (Fin k → A) (binSize s k) (binSize t k)).pmf g *
        mismatch (iidDist p k) (copies k a) (copies k y) (scale d ^ k) g) ≤ δ := by
  obtain ⟨ρ,hρ,g,h⟩ := missing_bound p a y d hy
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ g).add (ratio_small hds)
  rw [add_zero] at e
  filter_upwards [e.eventually (gt_mem_nhds hd)] with k hk
  apply (mean_error _ _ _ _ (pow_pos (scale_pos _) _) _ _).trans
  exact (add_le_add (h k) (div_le_div_of_nonneg_left (pow_pos (scale_pos _) _).le
    (pow_pos (scale_pos _) _) (bin_lower s k))).trans hk.le

theorem size_estimate {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    (binSize s k : ℝ) * binSize t k ≤ 4 * scale (s+t) ^ k := by
  apply le_trans (mul_le_mul (bin_upper hs k) (bin_upper ht k) (bin_pos _ _).le
    (by have := scale_pos s; positivity))
  unfold scale
  rw [add_mul, Real.exp_add, mul_pow]
  exact le_of_eq (by ring)

theorem small_budget {s t d ρ : ℝ} (h : s+t < d) (hp : 0 ≤ ρ) (hr : ρ < 1) :
    Tendsto (fun k : ℕ => 4 * (scale (s+t)^k / scale d^k) / Real.log 2 +
      ρ^k * (1+k*s + (1+k*t))) atTop (𝓝 0) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one hp hr
  have b := tendsto_pow_const_mul_const_pow_of_lt_one 1 hp hr
  simp only [pow_one] at b
  have g := (((ratio_small h).const_mul 4).div_const (Real.log 2)).add
    ((a.add (b.mul_const s)).add (a.add (b.mul_const t)))
  simp only [mul_zero,zero_div,zero_mul,add_zero] at g
  refine g.congr' (Eventually.of_forall fun k => ?_)
  dsimp
  ring

theorem eventual_secrecy (p : ProbDist Ω) (a : Ω → A) (w : Ω → W)
    {s t δ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : s+t < HC p a w) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      (∑ g, (randomLabel (Fin k → A) (binSize s k) (binSize t k)).pmf g *
        leakage (iidDist p k) (copies k a) (copies k w) g) ≤ δ := by
  obtain ⟨d,he,hdw⟩ := exists_between hw
  obtain ⟨ρ,hρ,g,h⟩ := heavy_bound p a w d hdw
  filter_upwards [(small_budget he hρ g).eventually (gt_mem_nhds hd)] with k hk
  apply (mean_leak _ _ _ _ (one_div_pos.mpr (pow_pos (scale_pos d) k)).le _ _).trans
  apply le_trans _ hk.le
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
    rw [← mul_div_assoc,mul_one,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (size_estimate hs ht k) (pow_pos (scale_pos _) _).le
  · have a1 : 0 ≤ log2 (binSize s k) := (mul_nonneg (by positivity) hs).trans (log_lower _ _)
    have a2 : 0 ≤ log2 (binSize t k) := (mul_nonneg (by positivity) ht).trans (log_lower _ _)
    exact mul_le_mul (h k) (add_le_add (log_upper hs k) (log_upper ht k))
      (add_nonneg a1 a2) (pow_nonneg hρ k)

/-- The public label, raw key, and local decoding functions for one code. -/
structure Binning (I A Y : Type) where
  m : ℕ
  l : ℕ
  ml : 0 < m
  kl : 0 < l
  pub : A → Fin m
  key : A → Fin l
  get : I → Fin m → Y → Fin l

def Meets (p : ProbDist Ω) (a : Ω → A) (w : Ω → W) (y : I → Ω → Y)
    (active : Finset I) (R δ : ℝ) (C : Binning I A Y) : Prop :=
  R ≤ log2 C.l ∧ log2 C.l - HC p (C.key ∘ a) ((C.pub ∘ a) ⊙ w) ≤ δ ∧
    ∀ i ∈ active, err p (C.key ∘ a) (fun v => C.get i (C.pub (a v)) (y i v)) ≤ δ

theorem reconciliation (p : ProbDist Ω) (a : Ω → A) (w : Ω → W) (y : I → Ω → Y)
    (active : Finset I) (hne : active.Nonempty) {R δ : ℝ} (hr : 0 < R) (hd : 0 < δ)
    (h : ∀ i ∈ active, R < HC p a w - HC p a (y i)) :
    ∀ᶠ k : ℕ in atTop, ∃ C : Binning I (Fin k → A) (Fin k → Y),
      Meets (iidDist p k) (copies k a) (copies k w) (fun i => copies k (y i))
        active (k*R) δ C := by
  have : Nonempty A := (pd_inhabited p).map a
  obtain ⟨i,hi,g⟩ := active.exists_max_image (fun j => HC p a (y j)) hne
  obtain ⟨s,hs,gs⟩ := exists_between (show HC p a (y i) < HC p a w - R by linarith [h i hi])
  obtain ⟨d,d1,d2⟩ := exists_between hs
  let ε := δ / (active.card + 2 : ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have pub : ∀ᶠ k : ℕ in atTop, ∀ j ∈ active,
      (∑ f, (randomLabel (Fin k → A) (binSize s k) (binSize R k)).pmf f *
        mismatch (iidDist p k) (copies k a) (copies k (y j)) (scale d ^ k) f) ≤ ε := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact eventual_error p a (y j) ((g j hj).trans_lt d1) d2 he
  have sec := eventual_secrecy p a w ((HC_nonneg p a (y i)).trans hs.le) hr.le
    (by linarith only [gs] : s + R < HC p a w) he
  filter_upwards [pub,sec] with k hpub hsec
  let q := randomLabel (Fin k → A) (binSize s k) (binSize R k)
  let u := fun j => mismatch (m := binSize s k) (l := binSize R k)
    (iidDist p k) (copies k a) (copies k (y j)) (scale d ^ k)
  obtain ⟨f,hf,hg⟩ := select_seed q active _ u (fun f => leak_nn _ _ _ f)
    (fun _ _ => estErrorProb_nonneg _ _) δ hd hsec hpub
  exact ⟨⟨_,_,NeZero.pos _,NeZero.pos _,pubBin f,secBin f,
      fun j => guess (iidDist p k) (copies k a) (copies k (y j)) (scale d ^ k) f⟩,
    log_lower R k,hf,hg⟩

run_cmd do
  for result in #[``ratio_small,
      ``eventual_error,
      ``size_estimate,
      ``small_budget,
      ``eventual_secrecy,
      ``reconciliation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
