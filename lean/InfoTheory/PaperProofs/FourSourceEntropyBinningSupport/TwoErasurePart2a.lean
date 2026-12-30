import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart1
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConverseTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Minimax

/-!
# One-Dimensional Blackwell Contact-Set Nesting (Lemma 2)

Formalizes **Lemma 2 (`lem:blackwell`)** of the manuscript:
For binary `X ~ Bern(p)` (`0 < p < 1`) and any finite channel `W : Channel Bool Y`,
for every increasing sequence `0 = σ_0 < σ_1 < ... < σ_{r₀+1} = L` (`L = h₂(p)`),
there exists a Markov chain `U_0 - U_1 - ... - U_{r₀+1} - X` with `U_0 = const`,
`U_{r₀+1} = X`, and `|U_k| ≤ 4` (`1 ≤ k ≤ r₀`) such that `I(U_k; X) = σ_k` and
`I(U_k; Y) = ℓ(σ_k)` simultaneously for all `0 ≤ k ≤ r₀ + 1`.
-/

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 1. Mutual information curve `K` and lower boundary `ℓ(t)` -/

/-- The mutual-information region `K = { (I(U; X), I(U; Y)) | U - X - Y }` for a channel `W : Channel X Y`. -/
def mutualInfoCurve {X Y : Type} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) : Set (ℝ × ℝ) :=
  { pair | ∃ (U : Type) (_ : Fintype U) (Q : Channel X U),
      let J := coupleAux (jointOfChannel PX W) Q
      pair = (mutualInfo (J.map (fun t => (t.1, t.2.1))),
              mutualInfo (J.map (fun t => (t.1, t.2.2)))) }

/-- The lower boundary `ℓ(t) := inf { u | (t, u) ∈ K }` of the mutual-information curve. -/
def lowerBoundary {X Y : Type} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) (t : ℝ) : ℝ :=
  sInf { u : ℝ | (t, u) ∈ mutualInfoCurve PX W }

/-- Bernoulli distribution on `Bool` with `P(true) = x`, `P(false) = 1 - x`. -/
def bernDist (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ProbDist Bool :=
  { pmf := fun b => if b then x else 1 - x
    nonneg := fun b => by cases b <;> simp <;> linarith
    sum_one := by simp [Fintype.sum_bool] }

/-- `shannonEntropy (bernDist x hx0 hx1) = binaryEntropy x`. -/
lemma shannonEntropy_bernDist (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    shannonEntropy (bernDist x hx0 hx1) = binaryEntropy x := by
  unfold shannonEntropy binaryEntropy bernDist
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]

/-- Helper: `negPLogP` expressed via `Real.mul_log`. -/
lemma negPLogP_eq_neg_mul_log_div (x : ℝ) (hx : 0 ≤ x) :
    negPLogP x = -(x * Real.log x / Real.log 2) := by
  unfold negPLogP log2
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [if_neg (not_le.mpr hpos)]; ring

/-- `binaryEntropy` is continuous on `[0, 1]`. -/
lemma continuousOn_binaryEntropy : ContinuousOn binaryEntropy (Set.Icc 0 1) := by
  have heq : Set.EqOn binaryEntropy (fun x => -(x * Real.log x / Real.log 2) - ((1 - x) * Real.log (1 - x) / Real.log 2)) (Set.Icc 0 1) := by
    intro x ⟨hx0, hx1⟩
    unfold binaryEntropy
    rw [negPLogP_eq_neg_mul_log_div x hx0, negPLogP_eq_neg_mul_log_div (1 - x) (by linarith)]
    ring
  refine ContinuousOn.congr ?_ heq
  exact ((Real.continuous_mul_log.div_const (Real.log 2)).neg.sub
    ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).div_const (Real.log 2))).continuousOn

/-- `binaryEntropy` is strictly concave on `[0, 1]`. -/
lemma strictConcaveOn_binaryEntropy : StrictConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  -- Use `strictConcaveOn_of_deriv2_neg` on `[0, 1]`!
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt binaryEntropy (-(Real.log x - Real.log (1 - x)) / Real.log 2) x := by
    intro x ⟨hx0, hx1⟩
    have h1mx : 0 < 1 - x := by linarith
    have hev : binaryEntropy =ᶠ[nhds x] fun t => -(t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2 := by
      filter_upwards [Ioo_mem_nhds hx0 hx1] with t ⟨ht0, ht1⟩
      unfold binaryEntropy
      rw [negPLogP_eq_neg_mul_log_div t ht0.le, negPLogP_eq_neg_mul_log_div (1 - t) (by linarith)]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
      ((hasDerivAt_id x).const_sub 1).mul ((Real.hasDerivAt_log h1mx.ne').comp x ((hasDerivAt_id x).const_sub 1))
    have hd := ((hd1.add hd2).neg).div_const (Real.log 2)
    convert hd using 1
    field_simp [hx0.ne', h1mx.ne', hlog2_pos.ne']
    ring
  have hderiv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => -(Real.log t - Real.log (1 - t)) / Real.log 2)
        (-(1 / x + 1 / (1 - x)) / Real.log 2) x := by
    intro x ⟨hx0, hx1⟩
    have h1mx : 0 < 1 - x := by linarith
    have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log h1mx.ne').comp x ((hasDerivAt_id x).const_sub 1)
    convert (((hd1.sub hd2).neg).div_const (Real.log 2)) using 1
    field_simp [hx0.ne', h1mx.ne', hlog2_pos.ne']
    ring
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) continuousOn_binaryEntropy
  intro x hx
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hx
  have h1 : deriv binaryEntropy =ᶠ[nhds x] fun t => -(Real.log t - Real.log (1 - t)) / Real.log 2 := by
    filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with t ht
    exact (hderiv1 t ht).deriv
  have h2 : deriv (deriv binaryEntropy) x = -(1 / x + 1 / (1 - x)) / Real.log 2 := by
    rw [Filter.EventuallyEq.deriv_eq h1]
    exact (hderiv2 x hx').deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [h2]
  have hpos : 0 < 1 / x + 1 / (1 - x) := add_pos (one_div_pos.mpr hx'.1) (one_div_pos.mpr (by linarith [hx'.2]))
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hlog2_pos

/-! ### 2. 1D supporting affine line for any concave function on `[0, 1]` -/

/-- Any concave function `g` on `[0, 1]` has a supporting affine line at any interior point `p ∈ (0, 1)`. -/
lemma exists_supporting_line_concave {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc 0 1) g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ s : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ g p + s * (x - p) := by
  -- For any x₁ ∈ [0, p) and x₂ ∈ (p, 1], secant slope on right ≤ secant slope on left!
  have hsec : ∀ x₁ ∈ Set.Ico (0 : ℝ) p, ∀ x₂ ∈ Set.Ioc p 1,
      (g x₂ - g p) / (x₂ - p) ≤ (g p - g x₁) / (p - x₁) := by
    intro x₁ ⟨hx1_0, hx1_p⟩ x₂ ⟨hp_x2, hx2_1⟩
    have hden1 : 0 < p - x₁ := by linarith
    have hden2 : 0 < x₂ - p := by linarith
    have hden : 0 < x₂ - x₁ := by linarith
    have ha : 0 ≤ (x₂ - p) / (x₂ - x₁) := div_nonneg hden2.le hden.le
    have hb : 0 ≤ (p - x₁) / (x₂ - x₁) := div_nonneg hden1.le hden.le
    have hab : (x₂ - p) / (x₂ - x₁) + (p - x₁) / (x₂ - x₁) = 1 := by field_simp [hden.ne']; ring
    have hcomb : ((x₂ - p) / (x₂ - x₁)) * x₁ + ((p - x₁) / (x₂ - x₁)) * x₂ = p := by
      field_simp [hden.ne']; ring
    have hc := hg.2 ⟨hx1_0, by linarith⟩ ⟨by linarith, hx2_1⟩ ha hb hab
    simp only [smul_eq_mul] at hc
    rw [hcomb] at hc
    rw [div_le_div_iff₀ hden2 hden1]
    have hmul : (x₂ - p) * g x₁ + (p - x₁) * g x₂ ≤ (x₂ - x₁) * g p := by
      have := mul_le_mul_of_nonneg_left hc hden.le
      have hl : (x₂ - x₁) * ((x₂ - p) / (x₂ - x₁) * g x₁ + (p - x₁) / (x₂ - x₁) * g x₂) =
          (x₂ - p) * g x₁ + (p - x₁) * g x₂ := by field_simp [hden.ne']
      linarith
    nlinarith
  let S : Set ℝ := { r | ∃ x₂ ∈ Set.Ioc p 1, r = (g x₂ - g p) / (x₂ - p) }
  have hS_ne : S.Nonempty := ⟨(g 1 - g p) / (1 - p), 1, ⟨hp1, le_rfl⟩, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(g p - g 0) / (p - 0), ?_⟩
    rintro _ ⟨x₂, hx₂, rfl⟩
    exact hsec 0 ⟨le_rfl, hp0⟩ x₂ hx₂
  refine ⟨sSup S, fun x ⟨hx0, hx1⟩ => ?_⟩
  rcases lt_trichotomy x p with hlt | rfl | hgt
  · have hle : sSup S ≤ (g p - g x) / (p - x) :=
      csSup_le hS_ne fun _ ⟨x₂, hx₂, hr⟩ => hr ▸ hsec x ⟨hx0, hlt⟩ x₂ hx₂
    have hpos : 0 < p - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith
  · simp
  · have hle : (g x - g p) / (x - p) ≤ sSup S :=
      le_csSup hS_bdd ⟨x, ⟨hgt, hx1⟩, rfl⟩
    have hpos : 0 < x - p := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith

/-! ### 3. Binary channel objective `D_q(x)`, contact set `S_q`, and 4-state mean-preserving spread -/

/-- For a binary-input channel `W : Channel Bool Y` and slope `q : ℝ`,
    `binaryDq W q x = H((1 - x) W₀ + x W₁) - q h₂(x)` on `[0, 1]`. -/
def binaryDq {Y : Type} [Fintype Y] (W : Channel Bool Y) (q x : ℝ) : ℝ :=
  (∑ y : Y, negPLogP ((1 - x) * (W false).pmf y + x * (W true).pmf y)) - q * binaryEntropy x

/-- On `[0, 1]`, `binaryDq W q x = H(mixW W x) - q * h₂(x)`. -/
lemma binaryDq_eq_entropy {Y : Type} [Fintype Y] (W : Channel Bool Y) (q : ℝ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryDq W q x = shannonEntropy (pushforward (bernDist x hx0 hx1) W) - q * binaryEntropy x := by
  unfold binaryDq shannonEntropy pushforward ProbDist.snd jointOfChannel bernDist
  congr 1; refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring_nf

/-- `binaryDq W q` is continuous on `[0, 1]`. -/
lemma continuousOn_binaryDq {Y : Type} [Fintype Y] (W : Channel Bool Y) (q : ℝ) :
    ContinuousOn (binaryDq W q) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun x => ∑ y : Y, negPLogP ((1 - x) * (W false).pmf y + x * (W true).pmf y)) (Set.Icc 0 1) := by
    have h_each : ∀ y : Y, ContinuousOn (fun x => negPLogP ((1 - x) * (W false).pmf y + x * (W true).pmf y)) (Set.Icc 0 1) := fun y => by
      have heq : Set.EqOn (fun x => negPLogP ((1 - x) * (W false).pmf y + x * (W true).pmf y))
          (fun x => -(((1 - x) * (W false).pmf y + x * (W true).pmf y) *
            Real.log ((1 - x) * (W false).pmf y + x * (W true).pmf y) / Real.log 2)) (Set.Icc 0 1) := by
        intro x ⟨hx0, hx1⟩
        exact negPLogP_eq_neg_mul_log_div _ (add_nonneg (mul_nonneg (by linarith) ((W false).nonneg y))
          (mul_nonneg hx0 ((W true).nonneg y)))
      refine ContinuousOn.congr ?_ heq
      have hlin : Continuous (fun x : ℝ => (1 - x) * (W false).pmf y + x * (W true).pmf y) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
      exact ((Real.continuous_mul_log.comp hlin).div_const (Real.log 2)).neg.continuousOn
    classical
    refine Finset.induction_on (Finset.univ : Finset Y) ?_ ?_
    · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 1))
    · intro a s ha ih
      convert (h_each a).add ih using 1
      ext x; simp [Finset.sum_insert ha]
  exact h1.sub (continuousOn_const.mul continuousOn_binaryEntropy)

/-- The 1D upper concave envelope of `binaryDq W q` on `[0, 1]`:
    for `x ∈ [0, 1]`, `concDq W q x = sup { (1 - λ) D_q(u) + λ D_q(v) | u, v ∈ [0, 1], (1 - λ)u + λv = x }`.
    (In 1D, Carathéodory on `[0, 1]` needs only 2 points!) -/
def concDq {Y : Type} [Fintype Y] (W : Channel Bool Y) (q x : ℝ) : ℝ :=
  sSup { val : ℝ | ∃ (u v lam : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - lam) * u + lam * v = x ∧
      val = (1 - lam) * binaryDq W q u + lam * binaryDq W q v }

/-- Upper bound on `binaryDq W q` on `[0, 1]`. -/
lemma binaryDq_bddAbove {Y : Type} [Fintype Y] (W : Channel Bool Y) (q : ℝ) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, binaryDq W q x ≤ M := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) (continuousOn_binaryDq W q)
  exact ⟨binaryDq W q x₀, fun x hx => hx₀ hx⟩

/-- `concDq W q` is bounded above by any upper bound on `binaryDq W q`. -/
lemma concDq_set_bddAbove {Y : Type} [Fintype Y] (W : Channel Bool Y) (q x : ℝ) :
    BddAbove { val : ℝ | ∃ (u v lam : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - lam) * u + lam * v = x ∧
      val = (1 - lam) * binaryDq W q u + lam * binaryDq W q v } := by
  obtain ⟨M, hM⟩ := binaryDq_bddAbove W q
  refine ⟨M, ?_⟩
  rintro _ ⟨u, v, lam, hu, hv, ⟨hl0, hl1⟩, _, rfl⟩
  have := hM u hu; have := hM v hv; nlinarith

/-- `binaryDq W q x ≤ concDq W q x` on `[0, 1]`. -/
lemma binaryDq_le_concDq {Y : Type} [Fintype Y] (W : Channel Bool Y) (q : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    binaryDq W q x ≤ concDq W q x :=
  le_csSup (concDq_set_bddAbove W q x) ⟨x, x, 0, hx, hx, ⟨le_rfl, zero_le_one⟩, by ring, by ring⟩

/-- Any finite convex combination of `binaryDq W q` values on `[0, 1]` with mean `x` is `≤ concDq W q x`. -/
lemma sum_binaryDq_le_concDq {Y : Type} [Fintype Y] (W : Channel Bool Y) (q : ℝ)
    {U : Type} [Fintype U] (w : U → ℝ) (hw_nn : ∀ u, 0 ≤ w u) (hw_sum : ∑ u, w u = 1)
    (z : U → ℝ) (hz : ∀ u, z u ∈ Set.Icc (0 : ℝ) 1) :
    ∑ u, w u * binaryDq W q (z u) ≤ concDq W q (∑ u, w u * z u) := by
  classical
  let x := ∑ u, w u * z u
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) (hz u).1
  have hx1 : x ≤ 1 := by
    calc x ≤ ∑ u, w u * 1 := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hz u).2 (hw_nn u)
      _ = 1 := by simp [hw_sum]
  -- Pair indices with z u < x against indices with z u > x (or directly: Carathéodory in ℝ²!)
  let P : Set (ℝ × ℝ) := Set.range (fun u : U => (z u, binaryDq W q (z u)))
  let target : ℝ × ℝ := (x, ∑ u, w u * binaryDq W q (z u))
  have hmem : target ∈ convexHull ℝ P := by
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨U, inferInstance, w, fun u => (z u, binaryDq W q (z u)), hw_nn, hw_sum, fun u => ⟨u, rfl⟩, ?_⟩
    apply Prod.ext
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum]; rfl
  -- In ℝ × ℝ, by Carathéodory (`convexHull_eq_union`), target is a convex combination of ≤ 3 points of P,
  -- and maximizing the 2nd coordinate at fixed 1st coordinate `x` is attained on an edge (≤ 2 points)!
  rw [convexHull_eq_union] at hmem
  simp only [Set.mem_iUnion] at hmem
  rcases hmem with ⟨t, ht_sub, ht_ind, ht_mem⟩
  rw [Finset.convexHull_eq] at ht_mem
  rcases ht_mem with ⟨g, hg_nn, hg_sum, hg_eq⟩
  -- For any point (x, y) = ∑_{e ∈ t} g(e) e, split t into {e | e.1 < x}, {e | e.1 = x}, {e | e.1 > x}!
  -- Even simpler: every convex combination of points (a_i, b_i) with ∑ g_i a_i = x is a convex combination of
  -- single points with a_i = x and pairs (a_i, a_j) with a_i < x < a_j!
  let M : ℝ := ∑ e ∈ t.filter (fun e => e.1 < x), g e * (x - e.1)
  have hM_eq : M = ∑ e ∈ t.filter (fun e => x < e.1), g e * (e.1 - x) := by
    have hsum1 : ∑ e ∈ t, g e * (e.1 - x) = 0 := by
      have hfst := congrArg Prod.fst hg_eq
      rw [Finset.centerMass_eq_of_sum_1 _ _ hg_sum, Prod.fst_sum] at hfst
      change ∑ e ∈ t, g e * e.1 = x at hfst
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hg_sum, one_mul, hfst, sub_self]
    have hpart : ∑ e ∈ t, g e * (e.1 - x) =
        (∑ e ∈ t.filter (fun e => e.1 < x), g e * (e.1 - x)) +
        (∑ e ∈ t.filter (fun e => e.1 = x), g e * (e.1 - x)) +
        (∑ e ∈ t.filter (fun e => x < e.1), g e * (e.1 - x)) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not t (fun e : ℝ × ℝ => e.1 < x) (fun e => g e * (e.1 - x))).symm
      rw [h1]
      have h2 := (Finset.sum_filter_add_sum_filter_not (t.filter (fun e : ℝ × ℝ => ¬ e.1 < x)) (fun e : ℝ × ℝ => e.1 = x) (fun e => g e * (e.1 - x))).symm
      rw [h2, ← add_assoc]
      congr 1
      · congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext e; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨he, _⟩, heq⟩; exact ⟨he, heq⟩
        · rintro ⟨he, heq⟩; exact ⟨⟨he, heq ▸ lt_irrefl _⟩, heq⟩
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext e; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨he, h1⟩, h2⟩; exact ⟨he, lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)⟩
        · rintro ⟨he, hgt⟩; exact ⟨⟨he, not_lt.mpr hgt.le⟩, hgt.ne'⟩
    have hmid : ∑ e ∈ t.filter (fun e => e.1 = x), g e * (e.1 - x) = 0 :=
      Finset.sum_eq_zero fun e he => by rw [(Finset.mem_filter.mp he).2, sub_self, mul_zero]
    have hneg : ∑ e ∈ t.filter (fun e => e.1 < x), g e * (e.1 - x) = -M := by
      dsimp only [M]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  have htarget2 : target.2 = ∑ e ∈ t, g e * e.2 := by
    have hsnd := congrArg Prod.snd hg_eq
    rw [Finset.centerMass_eq_of_sum_1 _ _ hg_sum, Prod.snd_sum] at hsnd
    exact hsnd.symm
  have he_in : ∀ e ∈ t, e.1 ∈ Set.Icc (0 : ℝ) 1 ∧ e.2 = binaryDq W q e.1 := fun e he => by
    obtain ⟨u, hu⟩ := ht_sub he
    rw [← hu]; exact ⟨hz u, rfl⟩
  change target.2 ≤ concDq W q x
  rw [htarget2]
  -- Bound ∑_{e ∈ t} g e * e.2 ≤ concDq W q x!
  have hpart2 : ∑ e ∈ t, g e * e.2 =
      (∑ e ∈ t.filter (fun e => e.1 = x), g e * e.2) +
      ((∑ e ∈ t.filter (fun e => e.1 < x), g e * e.2) +
       (∑ e ∈ t.filter (fun e => x < e.1), g e * e.2)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not t (fun e : ℝ × ℝ => e.1 = x) (fun e => g e * e.2)).symm
    rw [h1]; congr 1
    have h2 := (Finset.sum_filter_add_sum_filter_not (t.filter (fun e : ℝ × ℝ => ¬ e.1 = x)) (fun e : ℝ × ℝ => e.1 < x) (fun e => g e * e.2)).symm
    rw [h2]; congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl); ext e; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.ne⟩, h.2⟩⟩
    · apply Finset.sum_congr _ (fun _ _ => rfl); ext e; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨he, hne⟩, hnl⟩; exact ⟨he, lt_of_le_of_ne (not_lt.mp hnl) (Ne.symm hne)⟩
      · rintro ⟨he, hgt⟩; exact ⟨⟨he, hgt.ne'⟩, not_lt.mpr hgt.le⟩
  rw [hpart2]
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun e he =>
    mul_nonneg (hg_nn e (Finset.mem_filter.mp he).1) (by linarith [(Finset.mem_filter.mp he).2])
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · -- M = 0: all weight is on e.1 = x!
    have hlt0 : ∀ e ∈ t.filter (fun e => e.1 < x), g e = 0 := fun e he => by
      have hterm0 : g e * (x - e.1) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun e' he' => mul_nonneg (hg_nn e' (Finset.mem_filter.mp he').1)
          (by linarith [(Finset.mem_filter.mp he').2]))).mp hM0.symm e he
      exact (mul_eq_zero.mp hterm0).resolve_right (by linarith [(Finset.mem_filter.mp he).2])
    have hgt0 : ∀ e ∈ t.filter (fun e => x < e.1), g e = 0 := fun e he => by
      have hterm0 : g e * (e.1 - x) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun e' he' => mul_nonneg (hg_nn e' (Finset.mem_filter.mp he').1)
          (by linarith [(Finset.mem_filter.mp he').2]))).mp (hM_eq.symm.trans hM0.symm) e he
      exact (mul_eq_zero.mp hterm0).resolve_right (by linarith [(Finset.mem_filter.mp he).2])
    have hsum_eq1 : ∑ e ∈ t.filter (fun e => e.1 = x), g e = 1 := by
      have h := (Finset.sum_filter_add_sum_filter_not t (fun e : ℝ × ℝ => e.1 = x) g).symm
      rw [hg_sum] at h
      have hrest : ∑ e ∈ t.filter (fun e => ¬ e.1 = x), g e = 0 := Finset.sum_eq_zero fun e he => by
        rcases lt_or_gt_of_ne (Finset.mem_filter.mp he).2 with hlt | hgt
        · exact hlt0 e (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, hlt⟩)
        · exact hgt0 e (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, hgt⟩)
      linarith
    have h1 : ∑ e ∈ t.filter (fun e => e.1 < x), g e * e.2 = 0 :=
      Finset.sum_eq_zero fun e he => by rw [hlt0 e he, zero_mul]
    have h2 : ∑ e ∈ t.filter (fun e => x < e.1), g e * e.2 = 0 :=
      Finset.sum_eq_zero fun e he => by rw [hgt0 e he, zero_mul]
    rw [h1, h2, add_zero, add_zero]
    calc ∑ e ∈ t.filter (fun e => e.1 = x), g e * e.2
        = ∑ e ∈ t.filter (fun e => e.1 = x), g e * binaryDq W q x :=
          Finset.sum_congr rfl fun e he => by rw [(he_in e (Finset.mem_filter.mp he).1).2, (Finset.mem_filter.mp he).2]
      _ = binaryDq W q x := by rw [← Finset.sum_mul, hsum_eq1, one_mul]
      _ ≤ concDq W q x := binaryDq_le_concDq W q ⟨hx0, hx1⟩
  · -- M > 0: pair every e₁ < x with every e₂ > x with weight g(e₁) g(e₂) (e₂.1 - e₁.1) / M!
    let tL := t.filter (fun e => e.1 < x)
    let tR := t.filter (fun e => x < e.1)
    let tM := t.filter (fun e => e.1 = x)
    have hpair_id : (∑ e₁ ∈ tL, g e₁ * e₁.2) + (∑ e₂ ∈ tR, g e₂ * e₂.2) =
        ∑ e₁ ∈ tL, ∑ e₂ ∈ tR,
          (g e₁ * g e₂ * (e₂.1 - e₁.1) / M) *
            (((e₂.1 - x) / (e₂.1 - e₁.1)) * e₁.2 + ((x - e₁.1) / (e₂.1 - e₁.1)) * e₂.2) := by
      have hinner : ∀ e₁ ∈ tL, ∀ e₂ ∈ tR,
          (g e₁ * g e₂ * (e₂.1 - e₁.1) / M) *
            (((e₂.1 - x) / (e₂.1 - e₁.1)) * e₁.2 + ((x - e₁.1) / (e₂.1 - e₁.1)) * e₂.2) =
          (g e₁ * e₁.2) * (g e₂ * (e₂.1 - x) / M) + (g e₁ * (x - e₁.1) / M) * (g e₂ * e₂.2) := fun e₁ he₁ e₂ he₂ => by
        have hne : e₂.1 - e₁.1 ≠ 0 := by linarith [(Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2]
        field_simp [hne, hMpos.ne']
      calc (∑ e₁ ∈ tL, g e₁ * e₁.2) + (∑ e₂ ∈ tR, g e₂ * e₂.2)
          = (∑ e₁ ∈ tL, (g e₁ * e₁.2) * (∑ e₂ ∈ tR, g e₂ * (e₂.1 - x) / M)) +
            (∑ e₁ ∈ tL, (g e₁ * (x - e₁.1) / M) * (∑ e₂ ∈ tR, g e₂ * e₂.2)) := by
            have hR1 : ∑ e₂ ∈ tR, g e₂ * (e₂.1 - x) / M = 1 := by
              rw [← Finset.sum_div, ← hM_eq, div_self hMpos.ne']
            have hL1 : ∑ e₁ ∈ tL, g e₁ * (x - e₁.1) / M = 1 := by
              rw [← Finset.sum_div, div_self hMpos.ne']
            simp_rw [hR1, mul_one, ← Finset.sum_mul, hL1, one_mul]
        _ = ∑ e₁ ∈ tL, ∑ e₂ ∈ tR, ((g e₁ * e₁.2) * (g e₂ * (e₂.1 - x) / M) + (g e₁ * (x - e₁.1) / M) * (g e₂ * e₂.2)) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        _ = _ := Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => (hinner e₁ he₁ e₂ he₂).symm
    have hpair_wt : ∑ e₁ ∈ tL, ∑ e₂ ∈ tR, (g e₁ * g e₂ * (e₂.1 - e₁.1) / M) =
        (∑ e₁ ∈ tL, g e₁) + (∑ e₂ ∈ tR, g e₂) := by
      have hsplit : ∀ e₁ ∈ tL, ∀ e₂ ∈ tR,
          g e₁ * g e₂ * (e₂.1 - e₁.1) / M =
          g e₁ * (g e₂ * (e₂.1 - x) / M) + (g e₁ * (x - e₁.1) / M) * g e₂ := fun e₁ _ e₂ _ => by
        field_simp [hMpos.ne']; ring
      have hR1 : ∑ e₂ ∈ tR, g e₂ * (e₂.1 - x) / M = 1 := by rw [← Finset.sum_div, ← hM_eq, div_self hMpos.ne']
      have hL1 : ∑ e₁ ∈ tL, g e₁ * (x - e₁.1) / M = 1 := by rw [← Finset.sum_div, div_self hMpos.ne']
      calc ∑ e₁ ∈ tL, ∑ e₂ ∈ tR, (g e₁ * g e₂ * (e₂.1 - e₁.1) / M)
          = ∑ e₁ ∈ tL, ∑ e₂ ∈ tR, (g e₁ * (g e₂ * (e₂.1 - x) / M) + (g e₁ * (x - e₁.1) / M) * g e₂) :=
            Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => hsplit e₁ he₁ e₂ he₂
        _ = (∑ e₁ ∈ tL, g e₁ * ∑ e₂ ∈ tR, g e₂ * (e₂.1 - x) / M) +
            (∑ e₁ ∈ tL, g e₁ * (x - e₁.1) / M) * (∑ e₂ ∈ tR, g e₂) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1; exact (Finset.sum_mul _ _ _).symm
        _ = (∑ e₁ ∈ tL, g e₁) + (∑ e₂ ∈ tR, g e₂) := by rw [hR1, hL1, one_mul]; simp
    have hpair_le : (∑ e₁ ∈ tL, g e₁ * e₁.2) + (∑ e₂ ∈ tR, g e₂ * e₂.2) ≤
        ((∑ e₁ ∈ tL, g e₁) + (∑ e₂ ∈ tR, g e₂)) * concDq W q x := by
      rw [hpair_id, ← hpair_wt, Finset.sum_mul]
      refine Finset.sum_le_sum fun e₁ he₁ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun e₂ he₂ => ?_
      have h1lt : e₁.1 < x := (Finset.mem_filter.mp he₁).2
      have h2gt : x < e₂.1 := (Finset.mem_filter.mp he₂).2
      have hdiff : 0 < e₂.1 - e₁.1 := by linarith
      have hwt_nn : 0 ≤ g e₁ * g e₂ * (e₂.1 - e₁.1) / M :=
        div_nonneg (mul_nonneg (mul_nonneg (hg_nn e₁ (Finset.mem_filter.mp he₁).1) (hg_nn e₂ (Finset.mem_filter.mp he₂).1)) hdiff.le) hMpos.le
      refine mul_le_mul_of_nonneg_left ?_ hwt_nn
      let lam := (x - e₁.1) / (e₂.1 - e₁.1)
      have h1mlam : 1 - lam = (e₂.1 - x) / (e₂.1 - e₁.1) := by dsimp only [lam]; field_simp [hdiff.ne']; ring
      rw [← h1mlam, (he_in e₁ (Finset.mem_filter.mp he₁).1).2, (he_in e₂ (Finset.mem_filter.mp he₂).1).2]
      exact le_csSup (concDq_set_bddAbove W q x)
        ⟨e₁.1, e₂.1, lam, (he_in e₁ (Finset.mem_filter.mp he₁).1).1, (he_in e₂ (Finset.mem_filter.mp he₂).1).1,
         ⟨div_nonneg (by linarith) hdiff.le, (div_le_one hdiff).mpr (by linarith)⟩,
         by dsimp only [lam]; field_simp [hdiff.ne']; ring, rfl⟩
    have hmid_le : ∑ e ∈ tM, g e * e.2 ≤ (∑ e ∈ tM, g e) * concDq W q x := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (hg_nn e (Finset.mem_filter.mp he).1)
      rw [(he_in e (Finset.mem_filter.mp he).1).2, (Finset.mem_filter.mp he).2]
      exact binaryDq_le_concDq W q ⟨hx0, hx1⟩
    have hsum_all : (∑ e ∈ tM, g e) + ((∑ e₁ ∈ tL, g e₁) + (∑ e₂ ∈ tR, g e₂)) = 1 := by
      have h1 := (Finset.sum_filter_add_sum_filter_not t (fun e : ℝ × ℝ => e.1 = x) g).symm
      rw [hg_sum] at h1; rw [h1]; congr 1
      have h2 := (Finset.sum_filter_add_sum_filter_not (t.filter (fun e : ℝ × ℝ => ¬ e.1 = x)) (fun e : ℝ × ℝ => e.1 < x) g).symm
      rw [h2]; congr 1
      · apply Finset.sum_congr _ (fun _ _ => rfl); ext e; simp only [tL, Finset.mem_filter]; exact ⟨fun h => ⟨⟨h.1, h.2.ne⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      · apply Finset.sum_congr _ (fun _ _ => rfl); ext e; simp only [tR, Finset.mem_filter]; constructor
        · rintro ⟨he, hgt⟩; exact ⟨⟨he, hgt.ne'⟩, not_lt.mpr hgt.le⟩
        · rintro ⟨⟨he, hne⟩, hnl⟩; exact ⟨he, lt_of_le_of_ne (not_lt.mp hnl) (Ne.symm hne)⟩
    calc (∑ e ∈ tM, g e * e.2) + ((∑ e₁ ∈ tL, g e₁ * e₁.2) + (∑ e₂ ∈ tR, g e₂ * e₂.2))
        ≤ (∑ e ∈ tM, g e) * concDq W q x + ((∑ e₁ ∈ tL, g e₁) + (∑ e₂ ∈ tR, g e₂)) * concDq W q x :=
          add_le_add hmid_le hpair_le
      _ = ((∑ e ∈ tM, g e) + ((∑ e₁ ∈ tL, g e₁) + (∑ e₂ ∈ tR, g e₂))) * concDq W q x := by ring
      _ = concDq W q x := by rw [hsum_all, one_mul]

/-- `concDq W q` is concave on `[0, 1]`. -/
lemma concaveOn_concDq {Y : Type} [Fintype Y] (W : Channel Bool Y) (q : ℝ) :
    ConcaveOn ℝ (Set.Icc 0 1) (concDq W q) := by
  refine ⟨convex_Icc 0 1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  -- For any two-point representations of x₁ and x₂, their convex combination is a 4-point representation of a x₁ + b x₂!
  have h1 : ∀ v₁ ∈ { val : ℝ | ∃ (u v lam : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - lam) * u + lam * v = x₁ ∧
      val = (1 - lam) * binaryDq W q u + lam * binaryDq W q v },
      ∀ v₂ ∈ { val : ℝ | ∃ (u v lam : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - lam) * u + lam * v = x₂ ∧
      val = (1 - lam) * binaryDq W q u + lam * binaryDq W q v },
      a * v₁ + b * v₂ ≤ concDq W q (a * x₁ + b * x₂) := by
    rintro _ ⟨u₁, v₁, l₁, hu₁, hv₁, ⟨hl10, hl11⟩, hmean₁, rfl⟩
    rintro _ ⟨u₂, v₂, l₂, hu₂, hv₂, ⟨hl20, hl21⟩, hmean₂, rfl⟩
    let w : Fin 4 → ℝ := ![a * (1 - l₁), a * l₁, b * (1 - l₂), b * l₂]
    let z : Fin 4 → ℝ := ![u₁, v₁, u₂, v₂]
    have hw_nn : ∀ i, 0 ≤ w i := fun i => by fin_cases i <;> simp [w] <;> nlinarith
    have hw_sum : ∑ i : Fin 4, w i = 1 := by rw [Fin.sum_univ_four]; simp [w]; linarith
    have hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1 := fun i => by fin_cases i <;> simpa [z]
    have hmean : ∑ i : Fin 4, w i * z i = a * x₁ + b * x₂ := by
      rw [Fin.sum_univ_four]; simp [w, z]; nlinarith
    have hval : ∑ i : Fin 4, w i * binaryDq W q (z i) =
        a * ((1 - l₁) * binaryDq W q u₁ + l₁ * binaryDq W q v₁) +
        b * ((1 - l₂) * binaryDq W q u₂ + l₂ * binaryDq W q v₂) := by
      rw [Fin.sum_univ_four]; simp [w, z]; ring
    rw [← hval, ← hmean]
    exact sum_binaryDq_le_concDq W q w hw_nn hw_sum z hz
  have hne1 : { val : ℝ | ∃ (u v lam : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - lam) * u + lam * v = x₁ ∧
      val = (1 - lam) * binaryDq W q u + lam * binaryDq W q v }.Nonempty :=
    ⟨binaryDq W q x₁, x₁, x₁, 0, hx₁, hx₁, ⟨le_rfl, zero_le_one⟩, by ring, by ring⟩
  have hne2 : { val : ℝ | ∃ (u v lam : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - lam) * u + lam * v = x₂ ∧
      val = (1 - lam) * binaryDq W q u + lam * binaryDq W q v }.Nonempty :=
    ⟨binaryDq W q x₂, x₂, x₂, 0, hx₂, hx₂, ⟨le_rfl, zero_le_one⟩, by ring, by ring⟩
  -- Take supremum over v₁ then v₂
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp only [zero_mul, zero_add, one_mul]
    exact le_rfl
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp only [zero_mul, add_zero, one_mul]
      exact le_rfl
    · have hstep1 : ∀ v₂ ∈ { val : ℝ | ∃ (u v lam : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
          lam ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - lam) * u + lam * v = x₂ ∧
          val = (1 - lam) * binaryDq W q u + lam * binaryDq W q v },
          a * concDq W q x₁ + b * v₂ ≤ concDq W q (a * x₁ + b * x₂) := fun v₂ hv₂ => by
        have hle : concDq W q x₁ ≤ (concDq W q (a * x₁ + b * x₂) - b * v₂) / a :=
          csSup_le hne1 fun v₁ hv₁ => (le_div_iff₀ ha_pos).mpr (by linarith [h1 v₁ hv₁ v₂ hv₂])
        have := (le_div_iff₀ ha_pos).mp hle; linarith
      have hle2 : concDq W q x₂ ≤ (concDq W q (a * x₁ + b * x₂) - a * concDq W q x₁) / b :=
        csSup_le hne2 fun v₂ hv₂ => (le_div_iff₀ hb_pos).mpr (by linarith [hstep1 v₂ hv₂])
      have := (le_div_iff₀ hb_pos).mp hle2; linarith

/-- `concDq W q p` is attained by a 2-point mean-`p` split on `[0, 1]` (by compactness). -/
lemma concDq_attained {Y : Type} [Fintype Y] (W : Channel Bool Y) (q : ℝ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (u v lam : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - lam) * u + lam * v = p ∧
      (1 - lam) * binaryDq W q u + lam * binaryDq W q v = concDq W q p := by
  let K : Set (ℝ × ℝ × ℝ) :=
    { t | t.1 ∈ Set.Icc 0 1 ∧ t.2.1 ∈ Set.Icc 0 1 ∧ t.2.2 ∈ Set.Icc 0 1 ∧
          (1 - t.2.2) * t.1 + t.2.2 * t.2.1 = p }
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hclosed : IsClosed K := by
      have h1 : IsClosed { t : ℝ × ℝ × ℝ | t.1 ∈ Set.Icc 0 1 } := isClosed_Icc.preimage continuous_fst
      have h2 : IsClosed { t : ℝ × ℝ × ℝ | t.2.1 ∈ Set.Icc 0 1 } := isClosed_Icc.preimage (continuous_fst.comp continuous_snd)
      have h3 : IsClosed { t : ℝ × ℝ × ℝ | t.2.2 ∈ Set.Icc 0 1 } := isClosed_Icc.preimage (continuous_snd.comp continuous_snd)
      have h4 : IsClosed { t : ℝ × ℝ × ℝ | (1 - t.2.2) * t.1 + t.2.2 * t.2.1 = p } :=
        isClosed_eq (((continuous_const.sub (continuous_snd.comp continuous_snd)).mul continuous_fst).add
          ((continuous_snd.comp continuous_snd).mul (continuous_fst.comp continuous_snd))) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    exact hbox.of_isClosed_subset hclosed fun t ht => ⟨ht.1, ht.2.1, ht.2.2.1⟩
  have hK_ne : K.Nonempty := ⟨(p, p, 0), hp, hp, ⟨le_rfl, zero_le_one⟩, by ring⟩
  let obj : ℝ × ℝ × ℝ → ℝ := fun t => (1 - t.2.2) * binaryDq W q t.1 + t.2.2 * binaryDq W q t.2.1
  have hobj_cont : ContinuousOn obj K := by
    have h1 : ContinuousOn (fun t : ℝ × ℝ × ℝ => binaryDq W q t.1) K :=
      (continuousOn_binaryDq W q).comp continuous_fst.continuousOn (fun t ht => ht.1)
    have h2 : ContinuousOn (fun t : ℝ × ℝ × ℝ => binaryDq W q t.2.1) K :=
      (continuousOn_binaryDq W q).comp (continuous_fst.comp continuous_snd).continuousOn (fun t ht => ht.2.1)
    exact ((continuous_const.sub (continuous_snd.comp continuous_snd)).continuousOn.mul h1).add
      ((continuous_snd.comp continuous_snd).continuousOn.mul h2)
  obtain ⟨⟨u, v, lam⟩, hmem, hmax⟩ := hK_compact.exists_isMaxOn hK_ne hobj_cont
  refine ⟨u, v, lam, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, ?_⟩
  unfold concDq
  apply le_antisymm
  · exact le_csSup (concDq_set_bddAbove W q p) ⟨u, v, lam, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, rfl⟩
  · refine csSup_le ⟨obj (u, v, lam), u, v, lam, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, rfl⟩ ?_
    rintro _ ⟨u', v', l', hu', hv', hl', hmean', rfl⟩
    have hmem' : (u', v', l') ∈ K := ⟨hu', hv', hl', hmean'⟩
    have hle : obj (u', v', l') ≤ obj (u, v, lam) := hmax hmem'
    exact hle

/-- **Contact-set exclusion (key step of Lemma 2)**:
    If `0 ≤ q < q' ≤ 1`, `A_q, A_{q'}` are affine lines supporting `binaryDq W q, binaryDq W q'`
    from above on `[0, 1]`, and `b_q^- < b_q^+` are both in the contact set `S_q`, then
    NO point of the open interval `(b_q^-, b_q^+)` lies in `S_{q'}`. -/
lemma contact_set_exclusion {Y : Type} [Fintype Y] (W : Channel Bool Y)
    {q q' : ℝ} (hqq' : q < q')
    {Aq Aq' : ℝ → ℝ}
    (hAq_aff : ∀ u v lam, Aq ((1 - lam) * u + lam * v) = (1 - lam) * Aq u + lam * Aq v)
    (hAq'_aff : ∀ u v lam, Aq' ((1 - lam) * u + lam * v) = (1 - lam) * Aq' u + lam * Aq' v)
    (hAq_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, binaryDq W q x ≤ Aq x)
    (hAq'_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, binaryDq W q' x ≤ Aq' x)
    {bL bR : ℝ} (hbL : bL ∈ Set.Icc (0 : ℝ) 1) (hbR : bR ∈ Set.Icc (0 : ℝ) 1) (hLR : bL < bR)
    (hcontactL : binaryDq W q bL = Aq bL) (hcontactR : binaryDq W q bR = Aq bR)
    {x : ℝ} (hxL : bL < x) (hxR : x < bR) :
    binaryDq W q' x < Aq' x := by
  let lam := (x - bL) / (bR - bL)
  have hdiff : 0 < bR - bL := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hdiff
  have h1mlam0 : 0 < 1 - lam := by dsimp only [lam]; rw [sub_pos, div_lt_one hdiff]; linarith
  have hcomb : (1 - lam) * bL + lam * bR = x := by dsimp only [lam]; field_simp [hdiff.ne']; ring
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hbL.1], by linarith [hbR.2]⟩
  have h1 : binaryDq W q x ≤ (1 - lam) * binaryDq W q bL + lam * binaryDq W q bR := by
    calc binaryDq W q x ≤ Aq x := hAq_ge x hx_mem
      _ = Aq ((1 - lam) * bL + lam * bR) := by rw [hcomb]
      _ = (1 - lam) * Aq bL + lam * Aq bR := hAq_aff bL bR lam
      _ = (1 - lam) * binaryDq W q bL + lam * binaryDq W q bR := by rw [hcontactL, hcontactR]
  have h2 : (1 - lam) * binaryEntropy bL + lam * binaryEntropy bR < binaryEntropy x := by
    have hsc := strictConcaveOn_binaryEntropy.2 hbL hbR hLR.ne h1mlam0 hlam0 (by ring)
    simp only [smul_eq_mul] at hsc; rwa [hcomb] at hsc
  have hDq'_eq : ∀ t, binaryDq W q' t = binaryDq W q t - (q' - q) * binaryEntropy t := fun t => by
    unfold binaryDq; ring
  have hstrict : binaryDq W q' x < (1 - lam) * binaryDq W q' bL + lam * binaryDq W q' bR := by
    rw [hDq'_eq x, hDq'_eq bL, hDq'_eq bR]
    have hqdiff : 0 < q' - q := by linarith
    nlinarith
  calc binaryDq W q' x < (1 - lam) * binaryDq W q' bL + lam * binaryDq W q' bR := hstrict
    _ ≤ (1 - lam) * Aq' bL + lam * Aq' bR :=
        add_le_add (mul_le_mul_of_nonneg_left (hAq'_ge bL hbL) h1mlam0.le)
          (mul_le_mul_of_nonneg_left (hAq'_ge bR hbR) hlam0.le)
    _ = Aq' ((1 - lam) * bL + lam * bR) := (hAq'_aff bL bR lam).symm
    _ = Aq' x := by rw [hcomb]

/-! ### 4. Mean-preserving spread kernel on `Fin 4` and Lemma 2 (`lem:blackwell`) -/

/-- A 4-point mean-`p` distribution on `[0, 1]`: weights `w : Fin 4 → ℝ` and atoms `x : Fin 4 → ℝ`. -/
structure FourPointLaw (p : ℝ) where
  w : Fin 4 → ℝ
  x : Fin 4 → ℝ
  w_nn : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1
  x_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1
  mean_eq : ∑ i, w i * x i = p

/-- A mean-preserving refinement (Blackwell dilation) from law `μ₁` to law `μ₂` on `Fin 4`:
    a stochastic kernel `K : Fin 4 → Fin 4 → ℝ` such that
    `∑ i, μ₁.w i * K i j = μ₂.w j` and `∑ j, K i j * μ₂.x j = μ₁.x i` (whenever `μ₁.w i > 0`). -/
structure MeanPreservingKernel {p : ℝ} (μ₁ μ₂ : FourPointLaw p) where
  K : Fin 4 → Fin 4 → ℝ
  K_nn : ∀ i j, 0 ≤ K i j
  K_sum : ∀ i, ∑ j, K i j = 1
  push_w : ∀ j, ∑ i, μ₁.w i * K i j = μ₂.w j
  martingale : ∀ i, 0 < μ₁.w i → ∑ j, K i j * μ₂.x j = μ₁.x i

/-- Any two-point split on `[aL, aR]` (`aL ≤ p ≤ aR`) is refined by any two-point split on
    `[bL, bR]` with `bL ≤ aL ≤ p ≤ aR ≤ bR`!
    Concretely, we represent a tagged mixture `(1 - θ) μ_nar + θ μ_wid` on `Fin 4` as:
    - state `0`: narrow left `aL` with weight `(1 - θ) * wNarL`
    - state `1`: narrow right `aR` with weight `(1 - θ) * wNarR`
    - state `2`: wide left `bL` with weight `θ * wWidL`
    - state `3`: wide right `bR` with weight `θ * wWidR`. -/
def twoPointWeightL (p u v : ℝ) : ℝ :=
  if u < v then (v - p) / (v - u) else 1

def twoPointWeightR (p u v : ℝ) : ℝ :=
  if u < v then (p - u) / (v - u) else 0

lemma twoPointWeights_props {p u v : ℝ} (hu : u ≤ p) (hv : p ≤ v) :
    0 ≤ twoPointWeightL p u v ∧ 0 ≤ twoPointWeightR p u v ∧
    twoPointWeightL p u v + twoPointWeightR p u v = 1 ∧
    twoPointWeightL p u v * u + twoPointWeightR p u v * v = p := by
  unfold twoPointWeightL twoPointWeightR
  by_cases h : u < v
  · rw [if_pos h, if_pos h]
    have hd : 0 < v - u := by linarith
    refine ⟨div_nonneg (by linarith) hd.le, div_nonneg (by linarith) hd.le, ?_, ?_⟩
    · field_simp [hd.ne']; ring
    · field_simp [hd.ne']; ring
  · rw [if_neg h, if_neg h]
    have hpeq : u = p := by linarith
    refine ⟨zero_le_one, le_rfl, by ring, by linarith⟩

/-- Tagged 4-point mixture `(1 - θ) μ_{aL, aR} + θ μ_{bL, bR}`. -/
def taggedFourPoint {p : ℝ} (aL aR bL bR θ : ℝ)
    (haL : aL ∈ Set.Icc (0 : ℝ) 1) (haR : aR ∈ Set.Icc (0 : ℝ) 1)
    (hbL : bL ∈ Set.Icc (0 : ℝ) 1) (hbR : bR ∈ Set.Icc (0 : ℝ) 1)
    (haL_p : aL ≤ p) (hp_aR : p ≤ aR) (hbL_p : bL ≤ p) (hp_bR : p ≤ bR)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : FourPointLaw p :=
  let wNL := twoPointWeightL p aL aR
  let wNR := twoPointWeightR p aL aR
  let wWL := twoPointWeightL p bL bR
  let wWR := twoPointWeightR p bL bR
  have hN := twoPointWeights_props haL_p hp_aR
  have hW := twoPointWeights_props hbL_p hp_bR
  { w := ![(1 - θ) * wNL, (1 - θ) * wNR, θ * wWL, θ * wWR]
    x := ![aL, aR, bL, bR]
    w_nn := fun i => by fin_cases i <;> simp <;> nlinarith [hN.1, hN.2.1, hW.1, hW.2.1]
    w_sum := by rw [Fin.sum_univ_four]; simp; nlinarith [hN.2.2.1, hW.2.2.1]
    x_mem := fun i => by fin_cases i <;> simpa
    mean_eq := by rw [Fin.sum_univ_four]; simp; nlinarith [hN.2.2.2, hW.2.2.2] }

/-- Any atom `x ∈ [bL, bR]` has a unique mean-preserving split onto `{bL, bR}` (when `bL < bR`, or `bL = x = bR`). -/
lemma split_onto_interval {x bL bR : ℝ} (hL : bL ≤ x) (hR : x ≤ bR) :
    let α := twoPointWeightL x bL bR
    let β := twoPointWeightR x bL bR
    0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ α * bL + β * bR = x :=
  twoPointWeights_props hL hR

/-- **Mean-preserving refinement between two tagged 4-point laws** in either case:
    - Case A (same slope `q`, `aL₁ = aL₂, aR₁ = aR₂, bL₁ = bL₂, bR₁ = bR₂`, `θ₁ ≤ θ₂`), OR
    - Case B (strictly nested intervals `bL₂ ≤ aL₂ ≤ bL₁ ≤ aL₁ ≤ p ≤ aR₁ ≤ bR₁ ≤ aR₂ ≤ bR₂`).
    In fact, BOTH cases are covered by a single explicit kernel whenever:
    either (`aL₁ = aL₂ ∧ aR₁ = aR₂ ∧ bL₁ = bL₂ ∧ bR₁ = bR₂ ∧ θ₁ ≤ θ₂`)
    or (`bL₂ ≤ aL₂ ∧ aL₂ ≤ bL₁ ∧ bL₁ ≤ aL₁ ∧ aR₁ ≤ bR₁ ∧ bR₁ ≤ aR₂ ∧ aR₂ ≤ bR₂`)! -/
lemma exists_kernel_same_slope {p : ℝ} {aL aR bL bR θ₁ θ₂ : ℝ}
    (haL : aL ∈ Set.Icc (0 : ℝ) 1) (haR : aR ∈ Set.Icc (0 : ℝ) 1)
    (hbL : bL ∈ Set.Icc (0 : ℝ) 1) (hbR : bR ∈ Set.Icc (0 : ℝ) 1)
    (hbL_aL : bL ≤ aL) (haL_p : aL ≤ p) (hp_aR : p ≤ aR) (haR_bR : aR ≤ bR)
    (hθ10 : 0 ≤ θ₁) (hθ12 : θ₁ ≤ θ₂) (hθ21 : θ₂ ≤ 1) :
    Nonempty (MeanPreservingKernel
      (taggedFourPoint aL aR bL bR θ₁ haL haR hbL hbR haL_p hp_aR (by linarith) (by linarith) hθ10 (by linarith))
      (taggedFourPoint aL aR bL bR θ₂ haL haR hbL hbR haL_p hp_aR (by linarith) (by linarith) (by linarith) hθ21)) := by
  let μ₁ := taggedFourPoint aL aR bL bR θ₁ haL haR hbL hbR haL_p hp_aR (by linarith) (by linarith) hθ10 (by linarith)
  let μ₂ := taggedFourPoint aL aR bL bR θ₂ haL haR hbL hbR haL_p hp_aR (by linarith) (by linarith) (by linarith) hθ21
  by_cases h1 : θ₁ = 1
  · -- θ₁ = θ₂ = 1: identity kernel!
    have h2 : θ₂ = 1 := le_antisymm hθ21 (h1 ▸ hθ12)
    refine ⟨{
      K := fun i j => if i = j then 1 else 0
      K_nn := fun i j => by split_ifs <;> norm_num
      K_sum := fun i => by simp
      push_w := fun j => by
        rw [Finset.sum_eq_single j]
        · simp [μ₁, μ₂, taggedFourPoint, h1, h2]
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      martingale := fun i _ => by
        rw [Finset.sum_eq_single i]
        · simp [μ₁, μ₂, taggedFourPoint]
        · intro j _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h }⟩
  · -- θ₁ < 1: split fraction γ = (θ₂ - θ₁) / (1 - θ₁) ∈ [0, 1] of states 0, 1 onto states 2, 3!
    have h1m : 0 < 1 - θ₁ := by linarith [lt_of_le_of_ne (le_trans hθ12 hθ21) h1]
    let γ := (θ₂ - θ₁) / (1 - θ₁)
    have hγ0 : 0 ≤ γ := div_nonneg (by linarith) h1m.le
    have hγ1 : γ ≤ 1 := (div_le_one h1m).mpr (by linarith)
    have hL := split_onto_interval hbL_aL (by linarith : aL ≤ bR)
    have hR := split_onto_interval (by linarith : bL ≤ aR) haR_bR
    let αL := twoPointWeightL aL bL bR
    let βL := twoPointWeightR aL bL bR
    let αR := twoPointWeightL aR bL bR
    let βR := twoPointWeightR aR bL bR
    let K : Fin 4 → Fin 4 → ℝ := ![
      ![1 - γ, 0, γ * αL, γ * βL],
      ![0, 1 - γ, γ * αR, γ * βR],
      ![0, 0, 1, 0],
      ![0, 0, 0, 1]
    ]
    -- Key identity: wNL * αL + wNR * αR = wWL and wNL * βL + wNR * βR = wWR!
    have hmixL : twoPointWeightL p aL aR * αL + twoPointWeightR p aL aR * αR = twoPointWeightL p bL bR := by
      have hN := twoPointWeights_props haL_p hp_aR
      have hW := twoPointWeights_props (by linarith : bL ≤ p) (by linarith : p ≤ bR)
      -- Both sides give the unique weight on bL in a convex combination on {bL, bR} with mean p!
      have hmean : (twoPointWeightL p aL aR * αL + twoPointWeightR p aL aR * αR) * bL +
          (twoPointWeightL p aL aR * βL + twoPointWeightR p aL aR * βR) * bR = p := by
        calc _ = twoPointWeightL p aL aR * (αL * bL + βL * bR) + twoPointWeightR p aL aR * (αR * bL + βR * bR) := by ring
          _ = twoPointWeightL p aL aR * aL + twoPointWeightR p aL aR * aR := by rw [hL.2.2.2, hR.2.2.2]
          _ = p := hN.2.2.2
      have hsum : (twoPointWeightL p aL aR * αL + twoPointWeightR p aL aR * αR) +
          (twoPointWeightL p aL aR * βL + twoPointWeightR p aL aR * βR) = 1 := by
        calc _ = twoPointWeightL p aL aR * (αL + βL) + twoPointWeightR p aL aR * (αR + βR) := by ring
          _ = twoPointWeightL p aL aR + twoPointWeightR p aL aR := by rw [hL.2.2.1, hR.2.2.1]; ring
          _ = 1 := hN.2.2.1
      by_cases hlt : bL < bR
      · have h1 : (twoPointWeightL p aL aR * αL + twoPointWeightR p aL aR * αR - twoPointWeightL p bL bR) * bL +
            (twoPointWeightL p aL aR * βL + twoPointWeightR p aL aR * βR - twoPointWeightR p bL bR) * bR = 0 := by
          linarith [hmean, hW.2.2.2]
        have h2 : (twoPointWeightL p aL aR * βL + twoPointWeightR p aL aR * βR - twoPointWeightR p bL bR) =
            -(twoPointWeightL p aL aR * αL + twoPointWeightR p aL aR * αR - twoPointWeightL p bL bR) := by
          linarith [hsum, hW.2.2.1]
        rw [h2] at h1
        have hsub : (twoPointWeightL p aL aR * αL + twoPointWeightR p aL aR * αR - twoPointWeightL p bL bR) * (bL - bR) = 0 := by
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (by linarith))
      · have hbeq : bL = bR := by linarith
        have haeq : aL = bL := by linarith
        have haeq2 : aR = bL := by linarith
        have h1 : αL = 1 := by dsimp only [αL, twoPointWeightL]; simp [hbeq]
        have h2 : αR = 1 := by dsimp only [αR, twoPointWeightL]; simp [hbeq]
        have h3 : twoPointWeightL p bL bR = 1 := by dsimp only [twoPointWeightL]; simp [hbeq]
        rw [h1, h2, h3, mul_one, mul_one, hN.2.2.1]
    have hmixR : twoPointWeightL p aL aR * βL + twoPointWeightR p aL aR * βR = twoPointWeightR p bL bR := by
      have hN := twoPointWeights_props haL_p hp_aR
      have hW := twoPointWeights_props (by linarith : bL ≤ p) (by linarith : p ≤ bR)
      have hsum : (twoPointWeightL p aL aR * αL + twoPointWeightR p aL aR * αR) +
          (twoPointWeightL p aL aR * βL + twoPointWeightR p aL aR * βR) = 1 := by
        calc _ = twoPointWeightL p aL aR * (αL + βL) + twoPointWeightR p aL aR * (αR + βR) := by ring
          _ = 1 := by rw [hL.2.2.1, hR.2.2.1]; linarith [hN.2.2.1]
      linarith [hmixL, hW.2.2.1]
    refine ⟨{
      K := K
      K_nn := fun i j => by
        fin_cases i <;> fin_cases j <;> simp [K] <;> nlinarith [hL.1, hL.2.1, hR.1, hR.2.1]
      K_sum := fun i => by
        fin_cases i <;> rw [Fin.sum_univ_four] <;> simp [K] <;> nlinarith [hL.2.2.1, hR.2.2.1]
      push_w := fun j => by
        fin_cases j <;> rw [Fin.sum_univ_four] <;> simp [μ₁, μ₂, taggedFourPoint, K]
        · have h1mγ : (1 - θ₁) * (1 - γ) = 1 - θ₂ := by dsimp only [γ]; field_simp [h1m.ne']; ring
          calc (1 - θ₁) * twoPointWeightL p aL aR * (1 - γ)
              = ((1 - θ₁) * (1 - γ)) * twoPointWeightL p aL aR := by ring
            _ = (1 - θ₂) * twoPointWeightL p aL aR := by rw [h1mγ]
        · have h1mγ : (1 - θ₁) * (1 - γ) = 1 - θ₂ := by dsimp only [γ]; field_simp [h1m.ne']; ring
          calc (1 - θ₁) * twoPointWeightR p aL aR * (1 - γ)
              = ((1 - θ₁) * (1 - γ)) * twoPointWeightR p aL aR := by ring
            _ = (1 - θ₂) * twoPointWeightR p aL aR := by rw [h1mγ]
        · have h1γ : (1 - θ₁) * γ = θ₂ - θ₁ := by dsimp only [γ]; field_simp [h1m.ne']
          have : (1 - θ₁) * twoPointWeightL p aL aR * (γ * αL) + (1 - θ₁) * twoPointWeightR p aL aR * (γ * αR) =
              ((1 - θ₁) * γ) * (twoPointWeightL p aL aR * αL + twoPointWeightR p aL aR * αR) := by ring
          rw [this, h1γ, hmixL]; ring
        · have h1γ : (1 - θ₁) * γ = θ₂ - θ₁ := by dsimp only [γ]; field_simp [h1m.ne']
          have : (1 - θ₁) * twoPointWeightL p aL aR * (γ * βL) + (1 - θ₁) * twoPointWeightR p aL aR * (γ * βR) =
              ((1 - θ₁) * γ) * (twoPointWeightL p aL aR * βL + twoPointWeightR p aL aR * βR) := by ring
          rw [this, h1γ, hmixR]; ring
      martingale := fun i _ => by
        fin_cases i <;> rw [Fin.sum_univ_four] <;> simp [μ₁, μ₂, taggedFourPoint, K]
        · calc (1 - γ) * aL + γ * αL * bL + γ * βL * bR = (1 - γ) * aL + γ * (αL * bL + βL * bR) := by ring
            _ = (1 - γ) * aL + γ * aL := by rw [hL.2.2.2]
            _ = aL := by ring
        · calc (1 - γ) * aR + γ * αR * bL + γ * βR * bR = (1 - γ) * aR + γ * (αR * bL + βR * bR) := by ring
            _ = (1 - γ) * aR + γ * aR := by rw [hR.2.2.2]
            _ = aR := by ring }⟩

/-- **Mean-preserving refinement between two tagged 4-point laws with nested supports**:
    If `bL₂ ≤ aL₂ ≤ bL₁ ≤ aL₁ ≤ p ≤ aR₁ ≤ bR₁ ≤ aR₂ ≤ bR₂`, then EVERY atom of `μ₁` lies in
    `[aL₂, aR₂] ⊆ [bL₂, bR₂]`, so splitting every atom of `μ₁` onto `{aL₂, aR₂}` with prob `1 - θ₂`
    and onto `{bL₂, bR₂}` with prob `θ₂` is a mean-preserving kernel from `μ₁` to `μ₂`! -/
lemma exists_kernel_nested {p : ℝ} {aL₁ aR₁ bL₁ bR₁ θ₁ aL₂ aR₂ bL₂ bR₂ θ₂ : ℝ}
    (haL₁ : aL₁ ∈ Set.Icc (0 : ℝ) 1) (haR₁ : aR₁ ∈ Set.Icc (0 : ℝ) 1)
    (hbL₁ : bL₁ ∈ Set.Icc (0 : ℝ) 1) (hbR₁ : bR₁ ∈ Set.Icc (0 : ℝ) 1)
    (haL₂ : aL₂ ∈ Set.Icc (0 : ℝ) 1) (haR₂ : aR₂ ∈ Set.Icc (0 : ℝ) 1)
    (hbL₂ : bL₂ ∈ Set.Icc (0 : ℝ) 1) (hbR₂ : bR₂ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : bL₂ ≤ aL₂) (h2 : aL₂ ≤ bL₁) (h3 : bL₁ ≤ aL₁) (h4 : aL₁ ≤ p)
    (h5 : p ≤ aR₁) (h6 : aR₁ ≤ bR₁) (h7 : bR₁ ≤ aR₂) (h8 : aR₂ ≤ bR₂)
    (hθ10 : 0 ≤ θ₁) (hθ11 : θ₁ ≤ 1) (hθ20 : 0 ≤ θ₂) (hθ21 : θ₂ ≤ 1) :
    Nonempty (MeanPreservingKernel
      (taggedFourPoint aL₁ aR₁ bL₁ bR₁ θ₁ haL₁ haR₁ hbL₁ hbR₁ h4 h5 (by linarith) (by linarith) hθ10 hθ11)
      (taggedFourPoint aL₂ aR₂ bL₂ bR₂ θ₂ haL₂ haR₂ hbL₂ hbR₂ (by linarith) (by linarith) (by linarith) (by linarith) hθ20 hθ21)) := by
  let μ₁ := taggedFourPoint (p := p) aL₁ aR₁ bL₁ bR₁ θ₁ haL₁ haR₁ hbL₁ hbR₁ h4 h5 (by linarith) (by linarith) hθ10 hθ11
  let μ₂ := taggedFourPoint (p := p) aL₂ aR₂ bL₂ bR₂ θ₂ haL₂ haR₂ hbL₂ hbR₂ (by linarith) (by linarith) (by linarith) (by linarith) hθ20 hθ21
  have hmem_a : ∀ i : Fin 4, aL₂ ≤ μ₁.x i ∧ μ₁.x i ≤ aR₂ := fun i => by
    fin_cases i <;> simp [μ₁, taggedFourPoint] <;> constructor <;> linarith
  have hmem_b : ∀ i : Fin 4, bL₂ ≤ μ₁.x i ∧ μ₁.x i ≤ bR₂ := fun i => by
    fin_cases i <;> simp [μ₁, taggedFourPoint] <;> constructor <;> linarith
  let K : Fin 4 → Fin 4 → ℝ := fun i =>
    ![(1 - θ₂) * twoPointWeightL (μ₁.x i) aL₂ aR₂,
      (1 - θ₂) * twoPointWeightR (μ₁.x i) aL₂ aR₂,
      θ₂ * twoPointWeightL (μ₁.x i) bL₂ bR₂,
      θ₂ * twoPointWeightR (μ₁.x i) bL₂ bR₂]
  -- Helper: for any interval [u, v] containing all μ₁.x i, ∑ i, μ₁.w i * twoPointWeightL (μ₁.x i) u v = twoPointWeightL p u v!
  have hpush_int : ∀ u v : ℝ, (∀ i, u ≤ μ₁.x i ∧ μ₁.x i ≤ v) → u ≤ p → p ≤ v →
      (∑ i : Fin 4, μ₁.w i * twoPointWeightL (μ₁.x i) u v = twoPointWeightL p u v) ∧
      (∑ i : Fin 4, μ₁.w i * twoPointWeightR (μ₁.x i) u v = twoPointWeightR p u v) := fun u v huv hup hpv => by
    by_cases hlt : u < v
    · have hd : 0 < v - u := by linarith
      unfold twoPointWeightL twoPointWeightR
      simp only [hlt, ↓reduceIte]
      constructor
      · calc ∑ i : Fin 4, μ₁.w i * ((v - μ₁.x i) / (v - u))
            = ((∑ i, μ₁.w i) * v - ∑ i, μ₁.w i * μ₁.x i) / (v - u) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = (v - p) / (v - u) := by rw [μ₁.w_sum, one_mul, μ₁.mean_eq]
      · calc ∑ i : Fin 4, μ₁.w i * ((μ₁.x i - u) / (v - u))
            = ((∑ i, μ₁.w i * μ₁.x i) - (∑ i, μ₁.w i) * u) / (v - u) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = (p - u) / (v - u) := by rw [μ₁.w_sum, one_mul, μ₁.mean_eq]
    · unfold twoPointWeightL twoPointWeightR
      simp only [hlt, ↓reduceIte, mul_one, mul_zero, μ₁.w_sum, Finset.sum_const_zero, and_self]
  have hpa := hpush_int aL₂ aR₂ hmem_a (by linarith) (by linarith)
  have hpb := hpush_int bL₂ bR₂ hmem_b (by linarith) (by linarith)
  refine ⟨{
    K := K
    K_nn := fun i j => by
      have ha := twoPointWeights_props (hmem_a i).1 (hmem_a i).2
      have hb := twoPointWeights_props (hmem_b i).1 (hmem_b i).2
      fin_cases j <;> simp [K] <;> nlinarith [ha.1, ha.2.1, hb.1, hb.2.1]
    K_sum := fun i => by
      have ha := twoPointWeights_props (hmem_a i).1 (hmem_a i).2
      have hb := twoPointWeights_props (hmem_b i).1 (hmem_b i).2
      rw [Fin.sum_univ_four]; simp [K]; nlinarith [ha.2.2.1, hb.2.2.1]
    push_w := fun j => by
      fin_cases j
      · change ∑ i, μ₁.w i * ((1 - θ₂) * twoPointWeightL (μ₁.x i) aL₂ aR₂) = (1 - θ₂) * twoPointWeightL p aL₂ aR₂
        rw [← hpa.1, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · change ∑ i, μ₁.w i * ((1 - θ₂) * twoPointWeightR (μ₁.x i) aL₂ aR₂) = (1 - θ₂) * twoPointWeightR p aL₂ aR₂
        rw [← hpa.2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · change ∑ i, μ₁.w i * (θ₂ * twoPointWeightL (μ₁.x i) bL₂ bR₂) = θ₂ * twoPointWeightL p bL₂ bR₂
        rw [← hpb.1, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · change ∑ i, μ₁.w i * (θ₂ * twoPointWeightR (μ₁.x i) bL₂ bR₂) = θ₂ * twoPointWeightR p bL₂ bR₂
        rw [← hpb.2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    martingale := fun i _ => by
      have ha := twoPointWeights_props (hmem_a i).1 (hmem_a i).2
      have hb := twoPointWeights_props (hmem_b i).1 (hmem_b i).2
      rw [Fin.sum_univ_four]; simp [taggedFourPoint, K]
      calc (1 - θ₂) * twoPointWeightL (μ₁.x i) aL₂ aR₂ * aL₂ +
            (1 - θ₂) * twoPointWeightR (μ₁.x i) aL₂ aR₂ * aR₂ +
              θ₂ * twoPointWeightL (μ₁.x i) bL₂ bR₂ * bL₂ + θ₂ * twoPointWeightR (μ₁.x i) bL₂ bR₂ * bR₂
          = (1 - θ₂) * (twoPointWeightL (μ₁.x i) aL₂ aR₂ * aL₂ + twoPointWeightR (μ₁.x i) aL₂ aR₂ * aR₂) +
            θ₂ * (twoPointWeightL (μ₁.x i) bL₂ bR₂ * bL₂ + twoPointWeightR (μ₁.x i) bL₂ bR₂ * bR₂) := by ring
        _ = (1 - θ₂) * μ₁.x i + θ₂ * μ₁.x i := by rw [ha.2.2.2, hb.2.2.2]
        _ = μ₁.x i := by ring }⟩

end InfoTheory.PaperProofs.FourSourceEntropyBinning
