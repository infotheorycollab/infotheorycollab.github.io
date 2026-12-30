import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Real analysis for the binary examples: second-derivative tests, the shape of the
erasure/symmetric difference function, and the skew-symmetric difference function. -/

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open Real Set

lemma concave_test {a b : ℝ} {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (h1 : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h2 : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (h3 : ∀ x ∈ Ioo a b, f'' x ≤ 0) : ConcaveOn ℝ (Icc a b) f := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Icc a b) hf
    ?_ ?_ ?_ <;> rw [interior_Icc]
  · exact fun x hx => (h1 x hx).hasDerivWithinAt
  · exact fun x hx => (h2 x hx).hasDerivWithinAt
  · exact h3

lemma strictConvex_test {a b : ℝ} {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (h1 : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h2 : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (h3 : ∀ x ∈ Ioo a b, 0 < f'' x) : StrictConvexOn ℝ (Icc a b) f := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc a b) hf ?_
  rw [interior_Icc]
  intro x hx
  have e : deriv f =ᶠ[nhds x] f' :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => (h1 y hy).deriv
  change 0 < deriv (deriv f) x
  rw [e.deriv_eq, (h2 x hx).deriv]
  exact h3 x hx

/-- Tangent lines of a concave function lie above it. -/
lemma tangent_le {S : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f) {x y d : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (hd : HasDerivAt f d x) : f y ≤ f x + d * (y - x) := by
  rcases lt_trichotomy x y with h | h | h
  · have := hf.slope_le_of_hasDerivAt hx hy h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at this; linarith
  · rw [h]; simp
  · have := hf.le_slope_of_hasDerivAt hy hx h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at this; linarith

/-- The shape used for the erasure/symmetric pair: symmetric about `1/2`, concave up to `a`, strictly
convex in the middle, and nonnegative at the centre. -/
theorem profile {g : ℝ → ℝ} {a : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2)
    (hc : ContinuousOn g (Icc 0 a)) (hs : ∀ q, g (1 - q) = g q) (h1 : ConcaveOn ℝ (Icc 0 a) g)
    (h2 : StrictConvexOn ℝ (Icc a (1 - a)) g) (g0 : g 0 = 0) (gh : 0 ≤ g (1 / 2)) :
    ∃ k ∈ Icc (0 : ℝ) 1, (∀ q ∈ Icc (0 : ℝ) 1, g q ≤ g k) ∧ g (1 / 2) < g k ∧
      (∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ g q) ∧
      ∀ (ι : Type) (s : Finset ι) (w x : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
        (∀ i ∈ s, x i ∈ Icc (0 : ℝ) 1) →
        g (1 / 2) * ∑ i ∈ s, w i * g (x i) ≤ g k * g (∑ i ∈ s, w i * x i) := by
  obtain ⟨k, hk, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ha0.le⟩ hc
  have hm : ∀ q ∈ Icc 0 a, g q ≤ g k := fun q hq => hmax hq
  have ma : a ∈ Icc (0 : ℝ) a := ⟨ha0.le, le_rfl⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) a := ⟨le_rfl, ha0.le⟩
  have aM : a ∈ Icc a (1 - a) := ⟨le_rfl, by linarith⟩
  have aM' : 1 - a ∈ Icc a (1 - a) := ⟨by linarith, le_rfl⟩
  -- the centre is the lowest point of the convex part
  have cen : ∀ q ∈ Icc a (1 - a), g (1 / 2) ≤ g q := by
    intro q hq
    have hq' : 1 - q ∈ Icc a (1 - a) := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have := h2.convexOn.2 hq hq' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * q + 1 / 2 * (1 - q) = (1 / 2 : ℝ) by ring, hs] at this
    linarith
  have cens : g (1 / 2) < g a := by
    have := h2.2 aM aM' (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * a + 1 / 2 * (1 - a) = (1 / 2 : ℝ) by ring, hs] at this
    linarith
  have hak : g a ≤ g k := hm a ma
  have mid : ∀ q ∈ Icc a (1 - a), g q ≤ g k := by
    intro q hq
    have := h2.convexOn.le_max_of_mem_Icc aM aM' hq
    rw [hs, max_self] at this; exact this.trans hak
  have left : ∀ q ∈ Icc (0 : ℝ) 1, q ≤ 1 / 2 → g q ≤ g k ∧ 0 ≤ g q ∧ (k ≤ q → g (1 / 2) ≤ g q) := by
    intro q hq h
    rcases le_total q a with c | c
    · refine ⟨hm q ⟨hq.1, c⟩, ?_, fun hkq => ?_⟩
      · have := h1.min_le_of_mem_Icc m0 ma ⟨hq.1, c⟩
        rw [g0] at this
        exact (le_min le_rfl (gh.trans cens.le)).trans this
      · have := h1.min_le_of_mem_Icc hk ma ⟨hkq, c⟩
        exact (le_min (cens.le.trans hak) cens.le).trans this
    · have mq : q ∈ Icc a (1 - a) := ⟨c, by linarith⟩
      exact ⟨mid q mq, gh.trans (cen q mq), fun _ => cen q mq⟩
  have all : ∀ q ∈ Icc (0 : ℝ) 1, g q ≤ g k ∧ 0 ≤ g q := by
    intro q hq
    rcases le_total q (1 / 2) with c | c
    · exact ⟨(left q hq c).1, (left q hq c).2.1⟩
    · have := left (1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩ (by linarith)
      rw [hs] at this; exact ⟨this.1, this.2.1⟩
  -- the concave majorant
  let G : ℝ → ℝ := fun q => g (min q k)
  have mono : MonotoneOn g (Icc 0 k) := by
    intro x hx y hy hxy
    have := h1.min_le_of_mem_Icc ⟨hx.1, hx.2.trans hk.2⟩ hk ⟨hxy, hy.2⟩
    rwa [min_eq_left (hm x ⟨hx.1, hx.2.trans hk.2⟩)] at this
  have img : (fun q : ℝ => min q k) '' Icc 0 1 ⊆ Icc 0 k := by
    rintro _ ⟨q, hq, rfl⟩; exact ⟨le_min hq.1 hk.1, min_le_right _ _⟩
  have imc : Convex ℝ ((fun q : ℝ => min q k) '' Icc 0 1) := by
    rw [convex_iff_ordConnected]
    exact (isPreconnected_Icc.image _ (by fun_prop)).ordConnected
  have Gc : ConcaveOn ℝ (Icc 0 1) G := by
    refine ConcaveOn.comp (g := g) (f := fun q : ℝ => min q k)
      (h1.subset (img.trans (Icc_subset_Icc le_rfl hk.2)) imc) ?_ (mono.mono img)
    exact (concaveOn_id (convex_Icc _ _)).inf (concaveOn_const _ (convex_Icc _ _))
  have Gge : ∀ q ∈ Icc (0 : ℝ) 1, g q ≤ G q := by
    intro q hq
    rcases le_total q k with c | c
    · simp only [G, min_eq_left c]; exact le_rfl
    · simp only [G, min_eq_right c]; exact (all q hq).1
  have half : ∀ (ι : Type) (s : Finset ι) (w x : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
      (∀ i ∈ s, x i ∈ Icc (0 : ℝ) 1) → ∑ i ∈ s, w i * x i ≤ 1 / 2 →
      g (1 / 2) * ∑ i ∈ s, w i * g (x i) ≤ g k * g (∑ i ∈ s, w i * x i) := by
    intro ι s w x hw h1w hx hle
    set q := ∑ i ∈ s, w i * x i
    have hq : q ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi).1, by linarith⟩
    have kpos : 0 ≤ g k := gh.trans (cens.le.trans hak)
    have S0 : 0 ≤ ∑ i ∈ s, w i * g (x i) :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (all _ (hx i hi)).2
    rcases le_total q k with c | c
    · have J := Gc.le_map_sum hw h1w hx
      simp only [smul_eq_mul] at J
      have e : G q = g q := by simp only [G, min_eq_left c]
      have : ∑ i ∈ s, w i * g (x i) ≤ g q := by
        rw [← e]
        exact (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (Gge _ (hx i hi)) (hw i hi)).trans J
      exact mul_le_mul (cens.le.trans hak) this S0 kpos
    · have : ∑ i ∈ s, w i * g (x i) ≤ g k := by
        refine (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (all _ (hx i hi)).1 (hw i hi)).trans_eq ?_
        rw [← Finset.sum_mul, h1w, one_mul]
      rw [mul_comm (g k)]
      exact mul_le_mul ((left q hq hle).2.2 c) this S0 (all q hq).2
  refine ⟨k, ⟨hk.1, by linarith [hk.2]⟩, fun q hq => (all q hq).1, cens.trans_le hak,
    fun q hq => (all q hq).2, fun ι s w x hw h1w hx => ?_⟩
  rcases le_total (∑ i ∈ s, w i * x i) (1 / 2) with c | c
  · exact half ι s w x hw h1w hx c
  · have e : ∑ i ∈ s, w i * (1 - x i) = 1 - ∑ i ∈ s, w i * x i := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h1w]
    have := half ι s w (fun i => 1 - x i) hw h1w
      (fun i hi => ⟨by linarith [(hx i hi).2], by linarith [(hx i hi).1]⟩) (by rw [e]; linarith)
    simpa only [e, hs] using this

/-! ### The erasure/symmetric difference function -/

/-- `I(X;Y₁) - I(X;Y₂)` in nats for `Y₁ = BEC(ε)`, `Y₂ = BSC(p)` at `P(X = 1) = q`. -/
def ebN (ε p q : ℝ) : ℝ := (1 - ε) * binEntropy q - binEntropy (p + (1 - 2 * p) * q) + binEntropy p

lemma ebN_symm (ε p q : ℝ) : ebN ε p (1 - q) = ebN ε p q := by
  unfold ebN
  rw [binEntropy_one_sub, show p + (1 - 2 * p) * (1 - q) = 1 - (p + (1 - 2 * p) * q) by ring,
    binEntropy_one_sub]

lemma ebN_zero (ε p : ℝ) : ebN ε p 0 = 0 := by simp [ebN]

lemma ebN_half (ε p : ℝ) : ebN ε p (1 / 2) = binEntropy p - ε * log 2 := by
  unfold ebN
  rw [show p + (1 - 2 * p) * (1 / 2) = (2 : ℝ)⁻¹ by ring, one_div, binEntropy_two_inv]; ring

lemma ebN_cont (ε p : ℝ) : Continuous (ebN ε p) := by unfold ebN; fun_prop

def ebN' (ε p q : ℝ) : ℝ := (1 - ε) * (log (1 - q) - log q) -
  (1 - 2 * p) * (log (1 - (p + (1 - 2 * p) * q)) - log (p + (1 - 2 * p) * q))
def ebN'' (ε p q : ℝ) : ℝ := (1 - 2 * p) ^ 2 / ((p + (1 - 2 * p) * q) * (1 - (p + (1 - 2 * p) * q)))
  - (1 - ε) / (q * (1 - q))

section
variable {ε p q : ℝ}

lemma conv_mem (p0 : 0 < p) (p1 : p < 1 / 2) (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 < p + (1 - 2 * p) * q ∧ p + (1 - 2 * p) * q < 1 := by
  have h : 0 < 1 - 2 * p := by linarith
  have a := mul_pos h hq.1
  have b := mul_lt_mul_of_pos_left hq.2 h
  exact ⟨by linarith, by linarith⟩

lemma ebN_d1 (p0 : 0 < p) (p1 : p < 1 / 2) (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (ebN ε p) (ebN' ε p q) q := by
  obtain ⟨r0, r1⟩ := conv_mem p0 p1 hq
  have hr : HasDerivAt (fun q => p + (1 - 2 * p) * q) (1 - 2 * p) q := by
    simpa using ((hasDerivAt_id q).const_mul (1 - 2 * p)).const_add p
  have a := (hasDerivAt_binEntropy hq.1.ne' hq.2.ne).const_mul (1 - ε)
  have b := (hasDerivAt_binEntropy r0.ne' r1.ne).comp q hr
  have := (a.sub b).add_const (binEntropy p)
  refine HasDerivAt.congr_deriv (f := ebN ε p) this ?_
  unfold ebN'; ring

lemma logdiff_d {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h0 : 0 < f x) (h1 : f x < 1) :
    HasDerivAt (fun y => log (1 - f y) - log (f y)) (-f' / (f x * (1 - f x))) x := by
  have k : (0 : ℝ) < 1 - f x := by linarith
  have a := (hf.const_sub 1).log k.ne'
  have b := hf.log h0.ne'
  convert a.sub b using 1
  field_simp; ring

lemma ebN_d2 (p0 : 0 < p) (p1 : p < 1 / 2) (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (ebN' ε p) (ebN'' ε p q) q := by
  obtain ⟨r0, r1⟩ := conv_mem p0 p1 hq
  have hr : HasDerivAt (fun q => p + (1 - 2 * p) * q) (1 - 2 * p) q := by
    simpa using ((hasDerivAt_id q).const_mul (1 - 2 * p)).const_add p
  have a := (logdiff_d (hasDerivAt_id q) hq.1 hq.2).const_mul (1 - ε)
  have b := (logdiff_d hr r0 r1).const_mul (1 - 2 * p)
  have := a.sub b
  refine HasDerivAt.congr_deriv (f := ebN' ε p) this ?_
  unfold ebN''; simp only [id]; ring

/-- The sign of the second derivative is that of `ε (1-2p)² q(1-q) - (1-ε) p(1-p)`. -/
lemma ebN''_eq (p0 : 0 < p) (p1 : p < 1 / 2) (hq : q ∈ Ioo (0 : ℝ) 1) :
    ebN'' ε p q = (ε * ((1 - 2 * p) ^ 2 * (q * (1 - q))) - (1 - ε) * (p * (1 - p))) /
      (((p + (1 - 2 * p) * q) * (1 - (p + (1 - 2 * p) * q))) * (q * (1 - q))) := by
  obtain ⟨r0, r1⟩ := conv_mem p0 p1 hq
  have a : (0 : ℝ) < 1 - (p + (1 - 2 * p) * q) := by linarith
  have b : (0 : ℝ) < 1 - q := by linarith [hq.2]
  have c := hq.1
  unfold ebN''
  rw [div_sub_div _ _ (mul_pos r0 a).ne' (mul_pos c b).ne']
  congr 1; ring

lemma ebN_den (p0 : 0 < p) (p1 : p < 1 / 2) (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 < ((p + (1 - 2 * p) * q) * (1 - (p + (1 - 2 * p) * q))) * (q * (1 - q)) := by
  obtain ⟨r0, r1⟩ := conv_mem p0 p1 hq
  exact mul_pos (mul_pos r0 (by linarith)) (mul_pos hq.1 (by linarith [hq.2]))

/-- Less-noisy range: the difference function is concave. -/
theorem ebN_concave (p0 : 0 < p) (p1 : p < 1 / 2) (e0 : 0 ≤ ε) (h : ε ≤ 4 * p * (1 - p)) :
    ConcaveOn ℝ (Icc 0 1) (ebN ε p) := by
  refine concave_test (ebN_cont ε p).continuousOn (fun x hx => ebN_d1 p0 p1 hx)
    (fun x hx => ebN_d2 p0 p1 hx) fun x hx => ?_
  rw [ebN''_eq p0 p1 hx]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (ebN_den p0 p1 hx).le
  have u : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have k := mul_le_mul_of_nonneg_left u (mul_nonneg e0 (sq_nonneg (1 - 2 * p)))
  nlinarith

/-- More-capable but not less-noisy range: the shape needed by `profile`. -/
theorem ebN_shape (p0 : 0 < p) (p1 : p < 1 / 2) (h : 4 * p * (1 - p) < ε) (e1 : ε < 1) :
    ∃ a, 0 < a ∧ a < 1 / 2 ∧ ConcaveOn ℝ (Icc 0 a) (ebN ε p) ∧
      StrictConvexOn ℝ (Icc a (1 - a)) (ebN ε p) := by
  have pp : 0 < p * (1 - p) := mul_pos p0 (by linarith)
  have e0 : 0 < ε := by nlinarith
  have s0 : 0 < (1 - 2 * p) ^ 2 := by have : 0 < 1 - 2 * p := by linarith
                                      positivity
  set c := ε * (1 - 2 * p) ^ 2 with hc
  have c0 : 0 < c := mul_pos e0 s0
  set d := (1 - ε) * (p * (1 - p)) with hd
  have d0 : 0 < d := mul_pos (by linarith) pp
  have hdc : 4 * d < c := by rw [hc, hd]; nlinarith
  set u := d / c with hu
  have u0 : 0 < u := div_pos d0 c0
  have u1 : 4 * u < 1 := by rw [hu, ← mul_div_assoc, div_lt_one c0]; exact hdc
  have cu : c * u = d := by rw [hu]; field_simp
  set t := √(1 - 4 * u) with ht
  have tt : t * t = 1 - 4 * u := mul_self_sqrt (by linarith)
  have t0 : 0 < t := sqrt_pos.mpr (by linarith)
  have t1 : t < 1 := by nlinarith
  have key : ∀ x, ε * ((1 - 2 * p) ^ 2 * (x * (1 - x))) - (1 - ε) * (p * (1 - p)) =
      c * (x - (1 - t) / 2) * ((1 + t) / 2 - x) := by
    intro x
    have : c * (x - (1 - t) / 2) * ((1 + t) / 2 - x) = c * (x * (1 - x)) - c * ((1 - t * t) / 4) := by
      ring
    rw [this, tt, show (1 - (1 - 4 * u)) / 4 = u by ring, cu, hc, hd]; ring
  refine ⟨(1 - t) / 2, by linarith, by linarith, ?_, ?_⟩
  · refine concave_test (ebN_cont ε p).continuousOn
      (fun x hx => ebN_d1 p0 p1 ⟨hx.1, by linarith [hx.2]⟩)
      (fun x hx => ebN_d2 p0 p1 ⟨hx.1, by linarith [hx.2]⟩) fun x hx => ?_
    have mx : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    rw [ebN''_eq p0 p1 mx, key]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (ebN_den p0 p1 mx).le
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos c0.le (by linarith [hx.2])) (by linarith [hx.2])
  · have mem : ∀ x ∈ Ioo ((1 - t) / 2) (1 - (1 - t) / 2), x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine strictConvex_test (ebN_cont ε p).continuousOn (fun x hx => ebN_d1 p0 p1 (mem x hx))
      (fun x hx => ebN_d2 p0 p1 (mem x hx)) fun x hx => ?_
    rw [ebN''_eq p0 p1 (mem x hx), key]
    exact div_pos (mul_pos (mul_pos c0 (by linarith [hx.1])) (by linarith [hx.2]))
      (ebN_den p0 p1 (mem x hx))
end

/-! ### The skew-symmetric difference function -/

/-- `I(X;Y₁) - I(X;Y₂)` in nats for the skew-symmetric channel at `P(X = 1) = t`. -/
def skN (q t : ℝ) : ℝ := binEntropy (q * t) - binEntropy (q * (1 - t)) + (1 - 2 * t) * binEntropy q

lemma skN_anti (q t : ℝ) : skN q (1 - t) = -skN q t := by
  unfold skN; rw [show 1 - (1 - t) = t by ring]; ring

lemma skN_cont (q : ℝ) : Continuous (skN q) := by unfold skN; fun_prop

lemma skN_zero (q : ℝ) : skN q 0 = 0 := by simp [skN]

lemma skN_half (q : ℝ) : skN q (1 / 2) = 0 := by
  have := skN_anti q (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at this; linarith

def skN' (q t : ℝ) : ℝ := q * (log (1 - q * t) - log (q * t)) +
  q * (log (1 - q * (1 - t)) - log (q * (1 - t))) - 2 * binEntropy q

section
variable {q t : ℝ}

lemma skN_d1 (q0 : 0 < q) (q1 : q < 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (skN q) (skN' q t) t := by
  have t' : 0 < 1 - t := by linarith [ht.2]
  have a0 := mul_pos q0 ht.1
  have b0 := mul_pos q0 t'
  have a1 : q * t < 1 := by nlinarith [ht.2]
  have b1 : q * (1 - t) < 1 := by nlinarith [ht.1]
  have e1 : HasDerivAt (fun t => q * t) q t := by simpa using (hasDerivAt_id t).const_mul q
  have e2 : HasDerivAt (fun t => q * (1 - t)) (-q) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).const_mul q
  have e3 : HasDerivAt (fun t : ℝ => (1 - 2 * t) * binEntropy q) (-2 * binEntropy q) t := by
    simpa using (((hasDerivAt_id t).const_mul 2).const_sub 1).mul_const (binEntropy q)
  have := (((hasDerivAt_binEntropy a0.ne' a1.ne).comp t e1).sub
    ((hasDerivAt_binEntropy b0.ne' b1.ne).comp t e2)).add e3
  refine HasDerivAt.congr_deriv (f := skN q) this ?_
  unfold skN'; ring

lemma skN_d2 (q0 : 0 < q) (q1 : q < 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (skN' q) (q * (-q / (q * t * (1 - q * t))) +
      q * (q / (q * (1 - t) * (1 - q * (1 - t))))) t := by
  have t' : 0 < 1 - t := by linarith [ht.2]
  have a0 := mul_pos q0 ht.1
  have b0 := mul_pos q0 t'
  have a1 : q * t < 1 := by nlinarith [ht.2]
  have b1 : q * (1 - t) < 1 := by nlinarith [ht.1]
  have e1 : HasDerivAt (fun t => q * t) q t := by simpa using (hasDerivAt_id t).const_mul q
  have e2 : HasDerivAt (fun t => q * (1 - t)) (-q) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).const_mul q
  have := (((logdiff_d e1 a0 a1).const_mul q).add ((logdiff_d e2 b0 b1).const_mul q)).sub_const
    (2 * binEntropy q)
  rw [neg_neg] at this
  exact this

theorem skN_concave (q0 : 0 < q) (q1 : q < 1) : ConcaveOn ℝ (Icc 0 (1 / 2)) (skN q) := by
  have mem : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), t ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  refine concave_test (skN_cont q).continuousOn (fun t ht => skN_d1 q0 q1 (mem t ht))
    (fun t ht => skN_d2 q0 q1 (mem t ht)) fun t ht => ?_
  have t0 := ht.1
  have t' : 0 < 1 - t := by linarith [ht.2]
  have a1 : 0 < 1 - q * t := by nlinarith [ht.2]
  have b1 : 0 < 1 - q * (1 - t) := by nlinarith [ht.1]
  have e : q * (-q / (q * t * (1 - q * t))) + q * (q / (q * (1 - t) * (1 - q * (1 - t)))) =
      -(q * ((1 - q) * (1 - 2 * t))) / (t * (1 - q * t) * ((1 - t) * (1 - q * (1 - t)))) := by
    field_simp; ring
  rw [e]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have := mul_nonneg q0.le (mul_nonneg (by linarith : 0 ≤ 1 - q) (by linarith [ht.2] : 0 ≤ 1 - 2 * t))
  linarith

lemma skN_nonneg (q0 : 0 < q) (q1 : q < 1) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : 0 ≤ skN q t := by
  have := (skN_concave q0 q1).min_le_of_mem_Icc ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ ht
  rwa [skN_zero, skN_half, min_self] at this
end

lemma log_split : log (1 / 10) = -log 2 - log 5 ∧ log (9 / 10) = 2 * log 3 - log 2 - log 5 ∧
    log (2 / 5) = log 2 - log 5 ∧ log (3 / 5) = log 3 - log 5 := by
  have h10 : log 10 = log 2 + log 5 := by rw [← log_mul] <;> norm_num
  have h9 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num, log_mul] <;> norm_num; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [log_div one_ne_zero (by norm_num), log_one, h10]; ring
  · rw [log_div (by norm_num) (by norm_num), h9, h10]; ring
  · rw [log_div (by norm_num) (by norm_num)]
  · rw [log_div (by norm_num) (by norm_num)]

/-- At parameter `1/2` the ratio `g(t)/(1-t)` is largest on `[0, 1/2]` at `t = 1/5`. -/
theorem skN_half_argmax :
    skN (1 / 2) (1 / 5) / (1 - 1 / 5) = 5 / 2 * log 2 - 3 / 2 * log 3 ∧
    ∀ t ∈ Icc (0 : ℝ) (1 / 2), skN (1 / 2) t / (1 - t) ≤ 5 / 2 * log 2 - 3 / 2 * log 3 := by
  obtain ⟨l1, l2, l3, l4⟩ := log_split
  have v : skN (1 / 2) (1 / 5) = 4 / 5 * (5 / 2 * log 2 - 3 / 2 * log 3) := by
    unfold skN
    rw [show (1 / 2 : ℝ) * (1 / 5) = 1 / 10 by norm_num,
      show (1 / 2 : ℝ) * (1 - 1 / 5) = 2 / 5 by norm_num, show binEntropy (1 / 2) = log 2 by
        rw [one_div, binEntropy_two_inv]]
    simp only [binEntropy, log_inv]
    rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num, show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num,
      l1, l2, l3, l4]
    ring
  have d : skN' (1 / 2) (1 / 5) = -(5 / 2 * log 2 - 3 / 2 * log 3) := by
    unfold skN'
    rw [show (1 / 2 : ℝ) * (1 / 5) = 1 / 10 by norm_num,
      show (1 / 2 : ℝ) * (1 - 1 / 5) = 2 / 5 by norm_num, show binEntropy (1 / 2) = log 2 by
        rw [one_div, binEntropy_two_inv], show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num,
      show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num, l1, l2, l3, l4]
    ring
  have m : (1 / 5 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, fun t ht => ?_⟩
  · rw [v, div_eq_iff (by norm_num)]; ring
  · have T := tangent_le (skN_concave (by norm_num) (by norm_num)) m ht
      (skN_d1 (q := 1 / 2) (t := 1 / 5) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩)
    rw [v, d] at T
    rw [div_le_iff₀ (by linarith [ht.2])]
    linarith

theorem skN_half_max : IsGreatest ((fun t => skN (1 / 2) t / (1 - t)) '' Icc 0 (1 / 2))
    (5 / 2 * log 2 - 3 / 2 * log 3) :=
  ⟨⟨1 / 5, ⟨by norm_num, by norm_num⟩, skN_half_argmax.1⟩, by
    rintro _ ⟨t, ht, rfl⟩; exact skN_half_argmax.2 t ht⟩

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
