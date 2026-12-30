import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Capacity

/-! Channels with a recoverable function `S = f(X)` at receiver 1 and receiver 2 less noisy on each
fiber of `f`: the inner bound is tight, the region has one auxiliary, and capacity is additive with
every partner. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge
open scoped Pointwise

variable {X Y Z Y₁ Y₂ X' Y₁' Y₂' S V V₁ V₂ : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁]
  [Fintype Y₂] [Fintype X'] [Fintype Y₁'] [Fintype Y₂'] [Fintype S] [Fintype V] [Fintype V₁]
  [Fintype V₂]

/-- Joint law of an auxiliary and a channel output. -/
def auxOut (P : ProbDist (V × X)) (A : DMC X Y) : ProbDist (V × Y) where
  pmf := fun t => ∑ x, P.pmf (t.1, x) * A.trans x t.2
  nonneg := fun t => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg _) (A.nonneg _ _)
  sum_one := by
    have := P.sum_one
    rw [Fintype.sum_prod_type] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, A.sum_one, mul_one]

/-- **Fiber-less-noisy channel** (toward receiver 1): `f(X)` is a function of `Y₁`, and whenever
the input is confined to one fiber of `f`, receiver 2 is less noisy than receiver 1. -/
def FiberLessNoisy (W : BroadcastChannel X Y₁ Y₂) (f : X → S) (g : Y₁ → S) : Prop :=
  (∀ x y, (marg1 W).trans x y ≠ 0 → g y = f x) ∧
  ∀ (s : S) (V : Type) [Fintype V] (P : ProbDist (V × X)), (∀ t, P.pmf t ≠ 0 → f t.2 = s) →
    mutualInfo (auxOut P (marg1 W)) ≤ mutualInfo (auxOut P (marg2 W))

lemma mutualInfo_auxOut (P : ProbDist (V × X)) (A : DMC X Y) :
    mutualInfo (auxOut P A) = ∑ v, negPLogP (∑ x, P.pmf (v, x))
      + ent (out A (∑ v, fun x => P.pmf (v, x))) - ∑ v, ent (out A fun x => P.pmf (v, x)) := by
  unfold mutualInfo shannonEntropy
  have h1 : ∀ v, (auxOut P A).fst.pmf v = ∑ x, P.pmf (v, x) := by
    intro v
    simp only [ProbDist.fst, auxOut]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, A.sum_one, mul_one]
  have h2 : ∀ y, (auxOut P A).snd.pmf y = out A (∑ v, fun x => P.pmf (v, x)) y := by
    intro y
    simp only [ProbDist.snd, auxOut, out, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simp only [h1, h2, Fintype.sum_prod_type]
  rfl

/-- Table form of the less-noisy condition on a fiber. -/
lemma fiber_gam {W : BroadcastChannel X Y₁ Y₂} {f : X → S} {g : Y₁ → S} (h : FiberLessNoisy W f g)
    (s : S) {n : V → X → ℝ} (hn : ∀ v, 0 ≤ n v) (hs : ∀ v x, n v x ≠ 0 → f x = s) :
    gam (marg1 W) (marg2 W) (∑ v, n v) ≤ ∑ v, gam (marg1 W) (marg2 W) (n v) := by
  set c := ∑ v, mass (n v) with hc
  have c0 : 0 ≤ c := Finset.sum_nonneg fun v _ => mass_nonneg (hn v)
  rcases c0.eq_or_lt with hz | hp
  · have : ∀ v, n v = 0 := fun v => eq_zero_of_mass (hn v)
      ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => mass_nonneg (hn v)).mp (hc.symm.trans hz.symm) v
        (Finset.mem_univ v))
    simp [this]
  · let P : ProbDist (V × X) :=
      { pmf := fun t => c⁻¹ * n t.1 t.2
        nonneg := fun t => mul_nonneg (inv_nonneg.mpr c0) (hn _ _)
        sum_one := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]; exact inv_mul_cancel₀ hp.ne' }
    have k := h.2 s V P fun t ht => hs t.1 t.2 (right_ne_zero_of_mul ht)
    rw [mutualInfo_auxOut, mutualInfo_auxOut] at k
    have e : ∀ v, (fun x => P.pmf (v, x)) = c⁻¹ • n v := fun v => rfl
    simp only [e, ← Finset.smul_sum] at k
    have k' : gam (marg1 W) (marg2 W) (c⁻¹ • ∑ v, n v) ≤
        ∑ v, gam (marg1 W) (marg2 W) (c⁻¹ • n v) := by
      unfold gam; rw [Finset.sum_sub_distrib]; linarith
    rw [gam_smul _ _ (inv_nonneg.mpr c0) (sum_nonneg_fun _ hn)] at k'
    simp only [fun v => gam_smul (marg1 W) (marg2 W) (inv_nonneg.mpr c0) (hn v),
      ← Finset.mul_sum] at k'
    exact le_of_mul_le_mul_left k' (inv_pos.mpr hp)

open Classical in
/-- Restrict a vector to a fiber. -/
def fib (f : X → S) (s : S) (v : X → ℝ) : X → ℝ := fun x => if f x = s then v x else 0

lemma fib_nonneg (f : X → S) (s : S) {v : X → ℝ} (hv : 0 ≤ v) : 0 ≤ fib f s v := by
  intro x; unfold fib; split_ifs; exacts [hv x, le_rfl]

lemma fib_sum (f : X → S) (v : X → ℝ) : ∑ s, fib f s v = v := by
  classical
  funext x; simp [fib]

lemma fib_sum_comm {ι : Type} [Fintype ι] (f : X → S) (s : S) (v : ι → X → ℝ) :
    fib f s (∑ i, v i) = ∑ i, fib f s (v i) := by
  funext x; unfold fib; simp only [Finset.sum_apply]; split_ifs <;> simp

lemma fib_support (f : X → S) (s : S) (v : X → ℝ) (x : X) (h : fib f s v x ≠ 0) : f x = s := by
  by_contra hc; exact h (by simp [fib, hc])

/-- Entropy is subadditive over sums of nonnegative vectors. -/
lemma ent_sum_le {ι : Type} [Fintype ι] (v : ι → Y → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ent (∑ i, v i) ≤ ∑ i, ent (v i) := by
  unfold ent
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  have hle : ∀ i, v i y ≤ ∑ j, v j y := fun i =>
    Finset.single_le_sum (fun j _ => hv j y) (Finset.mem_univ i)
  have h0 : 0 ≤ ∑ j, v j y := Finset.sum_nonneg fun j _ => hv j y
  rw [Finset.sum_apply, negPLogP_eq_mul h0, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [negPLogP_eq_mul (hv i y)]
  rcases (hv i y).eq_or_lt with h | h
  · have : v i y = 0 := h.symm
    simp [this]
  · refine mul_le_mul_of_nonneg_left (neg_le_neg ?_) (hv i y)
    exact div_le_div_of_nonneg_right (Real.log_le_log h (hle i)) (Real.log_nonneg (by norm_num))

variable {W : BroadcastChannel X Y₁ Y₂} {f : X → S} {g : Y₁ → S}

/-- Receiver 1 sees the fiber: its output entropy splits. -/
lemma ent_split (h : FiberLessNoisy W f g) (v : X → ℝ) :
    ent (out (marg1 W) v) = ∑ s, ent (out (marg1 W) (fib f s v)) := by
  classical
  unfold ent
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : ∀ s, out (marg1 W) (fib f s v) y = if g y = s then out (marg1 W) v y else 0 := by
    intro s
    unfold out
    have t : ∀ x, fib f s v x * (marg1 W).trans x y =
        if g y = s then v x * (marg1 W).trans x y else 0 := by
      intro x
      by_cases ht : (marg1 W).trans x y = 0
      · simp [ht]
      · rw [h.1 x y ht]; unfold fib; split_ifs <;> simp
    simp only [t]
    split_ifs <;> simp
  simp only [e, apply_ite negPLogP]
  simp [negPLogP]

/-- Splitting along the fibers does not increase `H(Y₁) - H(Y₂)`. -/
lemma gam_split_le (h : FiberLessNoisy W f g) {v : X → ℝ} (hv : 0 ≤ v) :
    ∑ s, gam (marg1 W) (marg2 W) (fib f s v) ≤ gam (marg1 W) (marg2 W) v := by
  unfold gam
  rw [Finset.sum_sub_distrib, ← ent_split h]
  have := ent_sum_le (fun s => out (marg2 W) (fib f s v)) fun s =>
    out_nonneg _ (fib_nonneg f s hv)
  rw [← out_sum, fib_sum] at this
  linarith

/-- The table in which the first auxiliary is `S = f(X)`. -/
def fibTab (f : X → S) (n : V₂ → X → ℝ) : S → V₂ → X → ℝ := fun s b => fib f s (n b)

lemma fibTab_nonneg (f : X → S) {n : V₂ → X → ℝ} (hn : ∀ b, 0 ≤ n b) (s : S) (b : V₂) :
    0 ≤ fibTab f n s b := fib_nonneg f s (hn b)

lemma fibTab_marg (f : X → S) (n : V₂ → X → ℝ) (b : V₂) : ∑ s, fibTab f n s b = n b :=
  fib_sum f (n b)

/-- `V₁ = S` is decodable at receiver 1, so the penalty `I(V₁;V₂|Y₁)` vanishes. -/
lemma pen_fibTab (h : FiberLessNoisy W f g) (n : V₂ → X → ℝ) : pen (marg1 W) (fibTab f n) = 0 := by
  have h0 : D0 (fun v => ent (out (marg1 W) v)) (fibTab f n) = ent (out (marg1 W) (∑ b, n b)) := by
    unfold D0; dsimp only; rw [Finset.sum_comm]; simp only [fibTab_marg]
  have h1 : D1 (fun v => ent (out (marg1 W) v)) (fibTab f n) = ent (out (marg1 W) (∑ b, n b)) := by
    unfold D1 fibTab; dsimp only; rw [ent_split h (∑ b, n b)]; simp only [fib_sum_comm]
  have h2 : D2 (fun v => ent (out (marg1 W) v)) (fibTab f n) = ∑ b, ent (out (marg1 W) (n b)) := by
    unfold D2; simp only [fibTab_marg]
  have h3 : D3 (fun v => ent (out (marg1 W) v)) (fibTab f n) = ∑ b, ent (out (marg1 W) (n b)) := by
    unfold D3; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (ent_split h (n b)).symm
  unfold pen; rw [h0, h1, h2, h3]; ring

/-- Replacing the first auxiliary by `S` dominates every relaxed rate vector. -/
theorem fiber_step (h : FiberLessNoisy W f g) {m : V₁ → V₂ → X → ℝ} (hm : ∀ a b, 0 ≤ m a b) :
    let m' := fibTab f fun b => ∑ a, m a b
    tmass m' = tmass m ∧ relax1 (marg1 W) (marg2 W) m ≤ rate1 (marg1 W) (marg2 W) m' ∧
      relax2 (marg1 W) (marg2 W) m = rate2 (marg1 W) (marg2 W) m' := by
  intro m'
  have hp : pen (marg1 W) m' = 0 := pen_fibTab h _
  have e2 : D2 (gam (marg1 W) (marg2 W)) m' = D2 (gam (marg1 W) (marg2 W)) m := by
    unfold D2; simp only [m', fibTab_marg]
  have e0 : D0 (gam (marg1 W) (marg2 W)) m' = D0 (gam (marg1 W) (marg2 W)) m := by
    unfold D0; rw [Finset.sum_comm]; simp only [m', fibTab_marg]; rw [Finset.sum_comm]
  have e3 : D3 (gam (marg1 W) (marg2 W)) m' ≤ D3 (gam (marg1 W) (marg2 W)) m := by
    unfold D3
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a b => gam (marg1 W) (marg2 W) (m a b))]
    refine Finset.sum_le_sum fun b _ => ?_
    calc ∑ s, gam (marg1 W) (marg2 W) (m' s b)
        ≤ ∑ s, ∑ a, gam (marg1 W) (marg2 W) (fib f s (m a b)) := Finset.sum_le_sum fun s _ => by
          simp only [m', fibTab, fib_sum_comm]
          exact fiber_gam h s (fun a => fib_nonneg f s (hm a b)) fun a x => fib_support f s _ x
      _ = ∑ a, ∑ s, gam (marg1 W) (marg2 W) (fib f s (m a b)) := Finset.sum_comm
      _ ≤ ∑ a, gam (marg1 W) (marg2 W) (m a b) :=
          Finset.sum_le_sum fun a _ => gam_split_le h (hm a b)
  refine ⟨?_, ?_, ?_⟩
  · rw [tmass_eq, tmass_eq]; congr 1
    rw [Finset.sum_comm]; simp only [m', fibTab_marg]; rw [Finset.sum_comm]
  · unfold rate1 relax1; rw [hp, e2]; linarith
  · unfold rate2 relax2; rw [hp, e2, e0]; ring

theorem fiber_dominated (h : FiberLessNoisy W f g) : Dominated (marg1 W) (marg2 W) := by
  intro V₁ V₂ _ _
  refine ⟨S, V₂, inferInstance, inferInstance, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3⟩ := fiber_step h hm
  exact ⟨_, fibTab_nonneg f fun b => sum_nonneg_fun _ fun a => hm a b, h1, h2, h3.le⟩

/-! ### The one-auxiliary region -/

/-- The region of a fiber-less-noisy channel:
`R₁ ≤ H(f(X)|Y₂,V,U)`, `R₂ ≤ I(V;Y₂|U) - I(V;Y₁|U)`. -/
def fiberRegion (W : BroadcastChannel X Y₁ Y₂) (f : X → S) : Set (ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V)
    (P : ProbDist (U × Unit × V × X)),
    R.1 ≤ condEntropy ((law1 P W).map fun t => (f t.2.2.2.1, (t.2.2.2.2.2, t.2.2.1, t.1))) ∧
    R.2 ≤ iV2Y2 P W - iV2Y1 P W}

/-- `H(f(X)|Y₂,V,U)` as a table sum. -/
lemma fiber_rate1 (h : FiberLessNoisy W f g) {U : Type} [Fintype U]
    (P : ProbDist (U × Unit × V × X)) :
    condEntropy ((law1 P W).map fun t => (f t.2.2.2.1, (t.2.2.2.2.2, t.2.2.1, t.1))) =
      ∑ u, rate1 (marg1 W) (marg2 W) (fibTab f (tab P u ())) := by
  classical
  -- the law with first auxiliary `f(X)`
  let P' : ProbDist (U × S × V × X) := P.map fun t => (t.1, f t.2.2.2, t.2.2.1, t.2.2.2)
  have hP' : ∀ u s b x, P'.pmf (u, s, b, x) = fibTab f (tab P u ()) s b x := by
    intro u s b x
    simp only [P', ProbDist.map, fibTab, fib, tab]
    rw [Finset.sum_eq_single (u, (), b, x)]
    · simp
    · rintro ⟨u', ⟨⟩, b', x'⟩ _ hne
      rw [if_neg]
      intro he
      simp only [Prod.mk.injEq] at he
      exact hne (by rw [he.1, he.2.2.1, he.2.2.2])
    · simp
  have hl : (law1 P W).map (fun t => (t.1, f t.2.2.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)) =
      law1 P' W := by
    refine ProbDist_ext fun ⟨u, s, b, x, y⟩ => ?_
    have e : (law1 P' W).pmf (u, s, b, x, y) = fibTab f (tab P u ()) s b x * W.trans x y := by
      rw [← hP']; rfl
    rw [e]
    simp only [ProbDist.map, fibTab, fib, tab, law1]
    rw [Finset.sum_eq_single (u, (), b, x, y)]
    · simp only [Prod.mk.injEq, and_true, true_and]; split_ifs <;> simp
    · rintro ⟨u', ⟨⟩, b', x', y'⟩ _ hne
      rw [if_neg]
      intro he
      simp only [Prod.mk.injEq] at he
      exact hne (by rw [he.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2])
    · simp
  obtain ⟨_, _, _, v, _, _⟩ := law_values P' W
  have ht : ∀ u, tab P' u = fibTab f (tab P u ()) := fun u => by
    funext s b x; exact hP' u s b x
  have hr : ∀ u, rate1 (marg1 W) (marg2 W) (fibTab f (tab P u ())) =
      relax1 (marg1 W) (marg2 W) (tab P' u) := by
    intro u; unfold rate1; rw [pen_fibTab h, ht]; ring
  simp only [hr]; rw [← v]
  -- `S` is a function of `Y₁` on the support
  have hz : Hf (law1 P' W) (fun t => (t.2.1, t.2.2.2.2.1, t.2.2.1, t.1)) =
      Hf (law1 P' W) (fun t => (t.2.2.2.2.1, t.2.2.1, t.1)) := by
    refine Hf_congr' _ _ _ fun s t hs ht' => ?_
    have key : ∀ t : U × S × V × X × (Y₁ × Y₂), (law1 P' W).pmf t ≠ 0 →
        t.2.1 = g t.2.2.2.2.1 := by
      rintro ⟨u, s, b, x, y1, y2⟩ hne
      have hne' : fibTab f (tab P u ()) s b x * W.trans x (y1, y2) ≠ 0 := by
        rw [← hP']; exact hne
      have a1 : f x = s := fib_support f s _ x (left_ne_zero_of_mul hne')
      have a2 : (marg1 W).trans x y1 ≠ 0 := by
        have : W.trans x (y1, y2) ≤ (marg1 W).trans x y1 :=
          Finset.single_le_sum (f := fun z => W.trans x (y1, z)) (fun z _ => W.nonneg _ _)
            (Finset.mem_univ y2)
        exact (lt_of_lt_of_le (lt_of_le_of_ne (W.nonneg _ _) (right_ne_zero_of_mul hne').symm)
          this).ne'
      exact (a1.symm.trans (h.1 x y1 a2).symm)
    simp only [Prod.mk.injEq]
    constructor
    · exact fun k => k.2
    · intro k; exact ⟨by rw [key s hs, key t ht', k.1], k⟩
  rw [condEntropy_map]
  unfold iV1Y1c iV1Y2c
  rw [cmi_eq, cmi_eq, hz, ← hl]
  simp only [Hf_map]
  have a1 := Hf_congr (law1 P W) (fun t => (f t.2.2.2.1, (t.2.2.2.2.2, t.2.2.1, t.1)))
    (fun t => (f t.2.2.2.1, t.2.2.2.2.2, t.2.2.1, t.1)) (by intro s t; simp)
  simp only [Function.comp_def]
  linarith

theorem fiberRegion_eq (h : FiberLessNoisy W f g) : fiberRegion W f = lmsyInner W := by
  rw [lmsyInner_eq]
  ext R
  constructor
  · rintro ⟨h1, h2, U, V, _, _, P, h3, h4⟩
    obtain ⟨_, _, _, _, v, _⟩ := law_values P W
    rw [fiber_rate1 h] at h3
    rw [v] at h4
    refine ⟨h1, h2, U, S, V, inferInstance, inferInstance, inferInstance,
      fun u => fibTab f (tab P u ()), fun u => fibTab_nonneg f fun b => tab_nonneg P u () b, ?_, h3,
      ?_⟩
    · rw [← tab_mass P]
      refine Finset.sum_congr rfl fun u _ => ?_
      have := (fiber_step h (m := tab P u) (tab_nonneg P u)).1
      simpa using this
    · refine h4.trans_eq (Finset.sum_congr rfl fun u _ => ?_)
      have := (fiber_step h (m := tab P u) (tab_nonneg P u)).2.2
      simpa using this
  · rintro ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h', h3, h4⟩
    let P : ProbDist (U × Unit × V₂ × X) :=
      { pmf := fun t => ∑ a, m t.1 a t.2.2.1 t.2.2.2
        nonneg := fun t => Finset.sum_nonneg fun a _ => hm _ _ _ _
        sum_one := by
          rw [← h']
          simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
          refine Finset.sum_congr rfl fun u _ => ?_
          unfold tmass mass
          rw [Finset.sum_comm (s := (Finset.univ : Finset V₁))]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm }
    have hP : ∀ u, tab P u () = fun b => ∑ a, m u a b := by
      intro u; funext b x; simp [tab, P]
    obtain ⟨_, _, _, _, v, _⟩ := law_values P W
    have hr2 : ∀ u, relax2 (marg1 W) (marg2 W) (tab P u) = relax2 (marg1 W) (marg2 W) (m u) := by
      intro u
      have e2 : D2 (gam (marg1 W) (marg2 W)) (tab P u) = D2 (gam (marg1 W) (marg2 W)) (m u) := by
        unfold D2; simp [hP]
      have e0 : D0 (gam (marg1 W) (marg2 W)) (tab P u) = D0 (gam (marg1 W) (marg2 W)) (m u) := by
        unfold D0; rw [Finset.sum_comm (s := (Finset.univ : Finset V₁))]; simp [hP]
      unfold relax2; rw [e2, e0]
    refine ⟨h1, h2, U, V₂, inferInstance, inferInstance, P, ?_, ?_⟩
    · rw [fiber_rate1 h]
      refine h3.trans (Finset.sum_le_sum fun u _ => ?_)
      rw [hP]
      refine le_trans ?_ (fiber_step h (hm u)).2.1
      unfold rate1; linarith [pen_nonneg (marg1 W) (hm u)]
    · rw [v]
      refine h4.trans (Finset.sum_le_sum fun u _ => ?_)
      rw [hr2]; unfold rate2; linarith [pen_nonneg (marg1 W) (hm u)]

/-- **Capacity of fiber-less-noisy channels.** -/
theorem fiber_capacity (hL : LMSYInnerBound) [Nonempty X] (h : FiberLessNoisy W f g) :
    secrecyCapacity W = closure (fiberRegion W f) ∧
    secrecyCapacity W = closure (lmsyInner W) := by
  rw [fiberRegion_eq h]
  exact ⟨capacity_of_dominated hL (fiber_dominated h), capacity_of_dominated hL (fiber_dominated h)⟩

/-- **Additivity with an arbitrary partner.** -/
theorem fiber_additive (hL : LMSYInnerBound) [Nonempty X] [Nonempty X'] (h : FiberLessNoisy W f g)
    (K : BroadcastChannel X' Y₁' Y₂') :
    secrecyCapacity (prodBC W K) = secrecyCapacity W + secrecyCapacity K ∧
    closure (lmsyInner (prodBC W K)) = closure (lmsyInner W) + closure (lmsyInner K) :=
  capacity_prod hL (fiber_dominated h) K

/-- Additivity when the first factor is fiber-less-noisy toward receiver 2. -/
theorem fiber_additive_rev (hL : LMSYInnerBound) [Nonempty X] [Nonempty X'] {g' : Y₂ → S}
    (h : FiberLessNoisy (swapBC W) f g') (K : BroadcastChannel X' Y₁' Y₂') :
    secrecyCapacity (prodBC W K) = secrecyCapacity W + secrecyCapacity K ∧
    closure (lmsyInner (prodBC W K)) = closure (lmsyInner W) + closure (lmsyInner K) := by
  have hd : Dominated (marg1 (swapBC W)) (marg2 (swapBC W)) := fiber_dominated h
  rw [marg1_swap, marg2_swap] at hd
  exact capacity_prod_rev hL hd K

/-- Every semi-deterministic channel is fiber-less-noisy. -/
theorem semidet_fiber [DecidableEq Y₁] (W : BroadcastChannel X Y₁ Y₂) (φ : X → Y₁)
    (hφ : ∀ x y, (marg1 W).trans x y = if φ x = y then 1 else 0) : FiberLessNoisy W φ id := by
  refine ⟨fun x y hne => ?_, fun s V _ P hP => ?_⟩
  · rw [hφ] at hne
    by_contra hc
    exact hne (if_neg fun h => hc h.symm)
  · have : mutualInfo (auxOut P (marg1 W)) = 0 := by
      rw [mutualInfo_eq_zero_iff_indep]
      have hv : ∀ v y, (auxOut P (marg1 W)).pmf (v, y) =
          (∑ x, P.pmf (v, x)) * if s = y then 1 else 0 := by
        intro v y
        simp only [auxOut, hφ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h0 : P.pmf (v, x) = 0
        · simp [h0]
        · rw [hP _ h0]
      refine ProbDist_ext fun ⟨v, y⟩ => ?_
      have hs : ∑ v, ∑ x, P.pmf (v, x) = 1 := by rw [← Fintype.sum_prod_type']; exact P.sum_one
      simp only [ProbDist.prod, ProbDist.fst, ProbDist.snd, hv, ← Finset.sum_mul, hs]
      simp [← Finset.mul_sum]
    rw [this]; exact mutualInfo_nonneg _

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
