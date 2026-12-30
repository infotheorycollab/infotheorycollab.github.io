import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Fiber
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Combination

/-! Attainment of auxiliary-variable maxima with `|V| = |X| + 2`, sum rates of regions, and
the outer-bound point for a channel next to its reversal. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge Filter Topology
open scoped Pointwise

variable {X Y Z Y₁ Y₂ X' Y₁' Y₂' S V V₁ V₂ : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁]
  [Fintype Y₂] [Fintype X'] [Fintype Y₁'] [Fintype Y₂'] [Fintype S] [Fintype V] [Fintype V₁]
  [Fintype V₂]

lemma negPLogP_continuous : Continuous negPLogP := by
  have e : negPLogP = fun p => Real.negMulLog (max p 0) / Real.log 2 := by
    funext p
    unfold negPLogP
    split_ifs with h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left (not_le.mp h).le]; unfold Real.negMulLog log2; ring
  rw [e]
  exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _

lemma gam_continuous (A : DMC X Y) (B : DMC X Z) : Continuous (gam A B) := by
  have h : ∀ {Y : Type} [Fintype Y] (A : DMC X Y), Continuous fun v => ent (out A v) := by
    intro Y _ A
    unfold ent out
    exact continuous_finsetSum _ fun y _ => negPLogP_continuous.comp
      (continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const)
  exact (h A).sub (h B)

/-- The pair `(Σ n_v, Σ φ(n_v))` of a family of total mass one lies in the convex hull of the graph
of `φ` over the simplex. -/
lemma family_mem_hull {φ : (X → ℝ) → ℝ} (hφ : Hom φ) {n : V → X → ℝ} (hn : ∀ v, 0 ≤ n v)
    (h1 : ∑ v, mass (n v) = 1) :
    (∑ v, n v, ∑ v, φ (n v)) ∈ convexHull ℝ ((fun q => (q, φ q)) '' stdSimplex ℝ X) := by
  classical
  have hne : ∃ v, mass (n v) ≠ 0 := by
    by_contra hc; push_neg at hc; simp [hc] at h1
  obtain ⟨v₀, hv₀⟩ := hne
  have hs : ∀ v, mass (n v) ≠ 0 → (mass (n v))⁻¹ • n v ∈ stdSimplex ℝ X := fun v hv =>
    ⟨fun x => mul_nonneg (inv_nonneg.mpr (mass_nonneg (hn v))) (hn v x), by
      have := mass_smul (mass (n v))⁻¹ (n v)
      rw [inv_mul_cancel₀ hv] at this; exact this⟩
  let z : V → (X → ℝ) × ℝ := fun v =>
    if mass (n v) = 0 then ((mass (n v₀))⁻¹ • n v₀, φ ((mass (n v₀))⁻¹ • n v₀))
    else ((mass (n v))⁻¹ • n v, φ ((mass (n v))⁻¹ • n v))
  have hz : ∀ v, z v ∈ convexHull ℝ ((fun q => (q, φ q)) '' stdSimplex ℝ X) := by
    intro v
    refine subset_convexHull ℝ _ ?_
    simp only [z]; split_ifs with h
    · exact ⟨_, hs v₀ hv₀, rfl⟩
    · exact ⟨_, hs v h, rfl⟩
  have key := (convex_convexHull ℝ ((fun q => (q, φ q)) '' stdSimplex ℝ X)).sum_mem
    (t := Finset.univ) (w := fun v => mass (n v)) (z := z) (fun v _ => mass_nonneg (hn v)) h1
    fun v _ => hz v
  have e : ∀ v, mass (n v) • z v = (n v, φ (n v)) := by
    intro v
    simp only [z]; split_ifs with h
    · have := eq_zero_of_mass (hn v) h
      have h0 : φ 0 = 0 := by simpa using hφ 0 le_rfl 0 le_rfl
      rw [this]; simp only [mass, Pi.zero_apply, Finset.sum_const_zero, zero_smul, h0]; rfl
    · rw [Prod.smul_mk, smul_smul, mul_inv_cancel₀ h, one_smul, smul_eq_mul,
        hφ _ (inv_nonneg.mpr (mass_nonneg (hn v))) _ (hn v), ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  simp only [e] at key
  convert key using 1
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

/-- Carathéodory reduction: `|X| + 2` auxiliary letters preserve `(Σ n_v, Σ φ(n_v))`. -/
lemma reduce_family {φ : (X → ℝ) → ℝ} (hφ : Hom φ) {n : V → X → ℝ} (hn : ∀ v, 0 ≤ n v)
    (h1 : ∑ v, mass (n v) = 1) : ∃ n' : Fin (Fintype.card X + 2) → X → ℝ, (∀ v, 0 ≤ n' v) ∧
      ∑ v, mass (n' v) = 1 ∧ ∑ v, n' v = ∑ v, n v ∧ ∑ v, φ (n' v) = ∑ v, φ (n v) := by
  classical
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hc⟩ :=
    eq_pos_convex_span_of_mem_convexHull (family_mem_hull hφ hn h1)
  have hcard : Fintype.card ι ≤ Fintype.card (Fin (Fintype.card X + 2)) := by
    have := hai.card_le_finrank_succ
    have hle := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hle
    simp only [Fintype.card_fin]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hq : ∀ i, (z i).1 ∈ stdSimplex ℝ X ∧ (z i).2 = φ (z i).1 := by
    intro i
    obtain ⟨q, hq, hqz⟩ := hz ⟨i, rfl⟩
    rw [← hqz]; exact ⟨hq, rfl⟩
  have h0 : φ 0 = 0 := by simpa using hφ 0 le_rfl 0 le_rfl
  set f : ι → X → ℝ := fun i => w i • (z i).1
  set n' : Fin (Fintype.card X + 2) → X → ℝ := Function.extend e f 0
  have ein : ∀ i, n' (e i) = f i := fun i => e.injective.extend_apply f 0 i
  have eout : ∀ j, j ∉ Set.range e → n' j = 0 := fun j hj =>
    Function.extend_apply' f (0 : Fin (Fintype.card X + 2) → X → ℝ) j hj
  have fsum : ∀ {M : Type} [AddCommMonoid M] (G : (X → ℝ) → M), G 0 = 0 →
      ∑ j, G (n' j) = ∑ i, G (f i) := by
    intro M _ G hG
    refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun i => ?_).symm
    · rw [eout j hj, hG]
    · rw [ein]
  refine ⟨n', ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [ein]; exact smul_nonneg (hw i).le (hq i).1.1
    · rw [eout j hj]
  · rw [fsum mass (by simp [mass]), ← hw1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mass_smul]; change _ * ∑ x, (z i).1 x = _; rw [(hq i).1.2, mul_one]
  · rw [fsum (fun v => v) rfl]
    have := congrArg Prod.fst hc
    rw [Prod.fst_sum] at this; exact this
  · rw [fsum φ h0]
    have := congrArg Prod.snd hc
    rw [Prod.snd_sum] at this
    change _ = ∑ v, φ (n v) at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ _ (hw i).le _ (hq i).1.1, ← (hq i).2]; rfl

/-- **Attainment.** `Σ_v φ(n_v) - ψ(Σ_v n_v)` has a maximum over all finite decompositions, and
`|X| + 2` letters suffice. -/
theorem exists_max_family [Nonempty X] {φ ψ : (X → ℝ) → ℝ} (hφ : Hom φ) (cφ : Continuous φ)
    (cψ : Continuous ψ) :
    ∃ n : Fin (Fintype.card X + 2) → X → ℝ, (∀ v, 0 ≤ n v) ∧ ∑ v, mass (n v) = 1 ∧
      ∀ (V' : Type) [Fintype V'] (n' : V' → X → ℝ), (∀ v, 0 ≤ n' v) → ∑ v, mass (n' v) = 1 →
        ∑ v, φ (n' v) - ψ (∑ v, n' v) ≤ ∑ v, φ (n v) - ψ (∑ v, n v) := by
  classical
  let K : Set (Fin (Fintype.card X + 2) → X → ℝ) := {n | (∀ v, 0 ≤ n v) ∧ ∑ v, mass (n v) = 1}
  have cm : Continuous fun n : Fin (Fintype.card X + 2) → X → ℝ => ∑ v, mass (n v) := by
    unfold mass; fun_prop
  have hclosed : IsClosed K := by
    have : K = Set.Ici (0 : Fin (Fintype.card X + 2) → X → ℝ) ∩ {n | ∑ v, mass (n v) = 1} := rfl
    rw [this]
    exact isClosed_Ici.inter (isClosed_eq cm continuous_const)
  have hsub : K ⊆ Set.Icc 0 1 := by
    rintro n ⟨hn, h1⟩
    refine ⟨hn, fun v x => ?_⟩
    have a : n v x ≤ mass (n v) :=
      Finset.single_le_sum (f := fun x => n v x) (fun x _ => hn v x) (Finset.mem_univ x)
    have b : mass (n v) ≤ ∑ v, mass (n v) :=
      Finset.single_le_sum (f := fun v => mass (n v)) (fun v _ => mass_nonneg (hn v))
        (Finset.mem_univ v)
    rw [h1] at b; exact a.trans b
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hne : K.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨fun v => if v = 0 then Pi.single x 1 else 0, fun v => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact Pi.single_nonneg.mpr zero_le_one
      · exact le_rfl
    · rw [Finset.sum_eq_single 0 (by intro b _ hb; simp [hb, mass]) (by simp)]
      simp [mass]
  have cF : Continuous fun n : Fin (Fintype.card X + 2) → X → ℝ =>
      ∑ v, φ (n v) - ψ (∑ v, n v) :=
    (continuous_finsetSum _ fun v _ => cφ.comp (continuous_apply v)).sub
      (cψ.comp (continuous_finsetSum _ fun v _ => continuous_apply v))
  obtain ⟨n, hn, hmax⟩ := hK.exists_isMaxOn hne cF.continuousOn
  refine ⟨n, hn.1, hn.2, fun V' _ n' hn' h1 => ?_⟩
  obtain ⟨k, k0, k1, k2, k3⟩ := reduce_family hφ hn' h1
  rw [← k2, ← k3]
  exact hmax (show k ∈ K from ⟨k0, k1⟩)

/-! ### Sum rates -/

/-- The set of sum rates of a region. -/
def sumRates (S : Set (ℝ × ℝ)) : Set ℝ := (fun R => R.1 + R.2) '' S

lemma sumRates_closure {S : Set (ℝ × ℝ)} {M : ℝ} (h : IsGreatest (sumRates S) M) :
    IsGreatest (sumRates (closure S)) M := by
  refine ⟨Set.image_mono subset_closure h.1, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  have : closure S ⊆ {R : ℝ × ℝ | R.1 + R.2 ≤ M} :=
    closure_minimal (fun R hR => h.2 ⟨R, hR, rfl⟩)
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  exact this hR

lemma sumRates_add {S T : Set (ℝ × ℝ)} {M N : ℝ} (h : IsGreatest (sumRates S) M)
    (k : IsGreatest (sumRates T) N) : IsGreatest (sumRates (S + T)) (M + N) := by
  obtain ⟨⟨R, hR, rfl⟩, h2⟩ := h
  obtain ⟨⟨P, hP, rfl⟩, k2⟩ := k
  refine ⟨⟨R + P, Set.add_mem_add hR hP, by simp; ring⟩, ?_⟩
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  have := h2 ⟨a, ha, rfl⟩
  have := k2 ⟨b, hb, rfl⟩
  dsimp only at *
  simp only [Prod.fst_add, Prod.snd_add]; linarith

lemma sumRates_swap (S : Set (ℝ × ℝ)) : sumRates (swapSet S) = sumRates S := by
  ext r
  constructor <;> rintro ⟨R, hR, rfl⟩ <;> exact ⟨(R.2, R.1), hR, add_comm _ _⟩

/-! ### Sum capacity of a fiber-less-noisy channel -/

variable {W : BroadcastChannel X Y₁ Y₂} {f : X → S} {g : Y₁ → S}

/-- `H(S|Y₂,V) + I(V;Y₂) - I(V;Y₁)` for the law `n` of `(V, X)`. -/
def capVal (W : BroadcastChannel X Y₁ Y₂) (f : X → S) (n : V → X → ℝ) : ℝ :=
  rate1 (marg1 W) (marg2 W) (fibTab f n) + rate2 (marg1 W) (marg2 W) (fibTab f n)

lemma capVal_eq (h : FiberLessNoisy W f g) (n : V → X → ℝ) :
    capVal W f n = ∑ v, (2 * gam (marg1 W) (marg2 W) (n v)
      - ∑ s, gam (marg1 W) (marg2 W) (fib f s (n v))) - gam (marg1 W) (marg2 W) (∑ v, n v) := by
  have e2 : D2 (gam (marg1 W) (marg2 W)) (fibTab f n) = ∑ v, gam (marg1 W) (marg2 W) (n v) := by
    unfold D2; simp only [fibTab_marg]
  have e0 : D0 (gam (marg1 W) (marg2 W)) (fibTab f n) = gam (marg1 W) (marg2 W) (∑ v, n v) := by
    unfold D0; rw [Finset.sum_comm]; simp only [fibTab_marg]
  have e3 : D3 (gam (marg1 W) (marg2 W)) (fibTab f n) =
      ∑ v, ∑ s, gam (marg1 W) (marg2 W) (fib f s (n v)) := by
    unfold D3; exact Finset.sum_comm
  unfold capVal rate1 rate2 relax1 relax2
  rw [pen_fibTab h, e2, e0, e3, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

lemma fib_smul (f : X → S) (s : S) (c : ℝ) (v : X → ℝ) : fib f s (c • v) = c • fib f s v := by
  funext x; unfold fib; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma fib_continuous (f : X → S) (s : S) : Continuous (fib f s) := by
  classical
  refine continuous_pi fun x => ?_
  unfold fib; by_cases h : f x = s
  · simp only [h, if_true]; exact continuous_apply x
  · simp only [h, if_false]; exact continuous_const

lemma tmass_fibTab (f : X → S) (n : V → X → ℝ) : tmass (fibTab f n) = ∑ v, mass (n v) := by
  rw [tmass_eq, Finset.sum_comm]; simp only [fibTab_marg, mass_sum]

/-- **Sum capacity of a fiber-less-noisy channel**, with an attained maximum. -/
theorem fiber_sum [Nonempty X] (h : FiberLessNoisy W f g) :
    ∃ n : Fin (Fintype.card X + 2) → X → ℝ, (∀ v, 0 ≤ n v) ∧ ∑ v, mass (n v) = 1 ∧
      (∀ (V' : Type) [Fintype V'] (n' : V' → X → ℝ), (∀ v, 0 ≤ n' v) → ∑ v, mass (n' v) = 1 →
        capVal W f n' ≤ capVal W f n) ∧
      IsGreatest (sumRates (InnerH (marg1 W) (marg2 W))) (capVal W f n) := by
  classical
  obtain ⟨n, hn, h1, hmax⟩ := exists_max_family (X := X)
    (φ := fun v => 2 * gam (marg1 W) (marg2 W) v - ∑ s, gam (marg1 W) (marg2 W) (fib f s v))
    (ψ := gam (marg1 W) (marg2 W))
    (by
      intro c hc v hv
      simp only [fib_smul, gam_smul _ _ hc hv, fun s => gam_smul (marg1 W) (marg2 W) hc
        (fib_nonneg f s hv), ← Finset.mul_sum]; ring)
    ((continuous_const.mul (gam_continuous _ _)).sub
      (continuous_finsetSum _ fun s _ => (gam_continuous _ _).comp (fib_continuous f s)))
    (gam_continuous _ _)
  have hmax' : ∀ (V' : Type) [Fintype V'] (n' : V' → X → ℝ), (∀ v, 0 ≤ n' v) →
      ∑ v, mass (n' v) = 1 → capVal W f n' ≤ capVal W f n := by
    intro V' _ n' hn' h1'
    rw [capVal_eq h, capVal_eq h]; exact hmax V' n' hn' h1'
  have bound : ∀ R ∈ InnerH (marg1 W) (marg2 W), R.1 + R.2 ≤ capVal W f n := by
    rintro R ⟨_, _, U, V₁, V₂, _, _, _, m, hm, hmu, h3, h4⟩
    have key : ∀ u, rate1 (marg1 W) (marg2 W) (m u) + rate2 (marg1 W) (marg2 W) (m u) ≤
        tmass (m u) * capVal W f n := by
      intro u
      obtain ⟨t1, t2, t3⟩ := fiber_step h (hm u)
      have p := pen_nonneg (marg1 W) (hm u)
      set n' : V₂ → X → ℝ := fun b => ∑ a, m u a b
      have hn' : ∀ b, 0 ≤ n' b := fun b => sum_nonneg_fun _ fun a => hm u a b
      have l : rate1 (marg1 W) (marg2 W) (m u) + rate2 (marg1 W) (marg2 W) (m u) ≤
          capVal W f n' := by
        unfold capVal
        have : rate1 (marg1 W) (marg2 W) (m u) ≤ relax1 (marg1 W) (marg2 W) (m u) := by
          unfold rate1; linarith
        have : rate2 (marg1 W) (marg2 W) (m u) ≤ relax2 (marg1 W) (marg2 W) (m u) := by
          unfold rate2; linarith
        linarith
      refine l.trans ?_
      have ht0 := tmass_nonneg (hm u)
      rcases ht0.eq_or_lt with hz | hp
      · have hzero : ∀ b, n' b = 0 := by
          have : ∑ b, mass (n' b) = 0 := by rw [← tmass_fibTab f n', t1, hz]
          intro b
          exact eq_zero_of_mass (hn' b) ((Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
            mass_nonneg (hn' b)).mp this b (Finset.mem_univ b))
        have hf0 : ∀ s, fib f s (0 : X → ℝ) = 0 := fun s => by funext x; simp [fib]
        rw [capVal_eq h, ← hz]; simp [hzero, hf0]
      · have hi : 0 ≤ (tmass (m u))⁻¹ := inv_nonneg.mpr ht0
        have k := hmax' V₂ (fun b => (tmass (m u))⁻¹ • n' b) (fun b => smul_nonneg hi (hn' b)) (by
          simp only [mass_smul, ← Finset.mul_sum]
          rw [← tmass_fibTab f n', t1]; exact inv_mul_cancel₀ hp.ne')
        have e : fibTab f (fun b => (tmass (m u))⁻¹ • n' b) =
            fun s b => (tmass (m u))⁻¹ • fibTab f n' s b := by
          funext s b; exact fib_smul f s _ _
        unfold capVal at k ⊢
        rw [e, (rate_smul _ _ hi (fibTab_nonneg f hn')).1,
          (rate_smul _ _ hi (fibTab_nonneg f hn')).2, ← mul_add, inv_mul_le_iff₀ hp] at k
        exact k
    calc R.1 + R.2 ≤ ∑ u, (rate1 (marg1 W) (marg2 W) (m u) + rate2 (marg1 W) (marg2 W) (m u)) := by
          rw [Finset.sum_add_distrib]; exact add_le_add h3 h4
      _ ≤ ∑ u, tmass (m u) * capVal W f n := Finset.sum_le_sum fun u _ => key u
      _ = capVal W f n := by rw [← Finset.sum_mul, hmu, one_mul]
  refine ⟨n, hn, h1, hmax', ?_, ?_⟩
  · obtain ⟨m', hm', t, k1, k2⟩ := exists_clip (marg1 W) (marg2 W) (fibTab_nonneg f hn)
    have hmem : (max 0 (rate1 (marg1 W) (marg2 W) (fibTab f n)),
        max 0 (rate2 (marg1 W) (marg2 W) (fibTab f n))) ∈ InnerH (marg1 W) (marg2 W) :=
      ⟨le_max_left _ _, le_max_left _ _, Unit, S, _, inferInstance, inferInstance, inferInstance,
        fun _ => m', fun _ => hm', by simp [t, tmass_fibTab, h1], by simpa using k1,
        by simpa using k2⟩
    refine ⟨_, hmem, le_antisymm (bound _ hmem) ?_⟩
    unfold capVal
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
  · rintro _ ⟨R, hR, rfl⟩; exact bound R hR

/-! ### The outer region of a channel next to its reversal -/

/-- **Reversal point.** For every channel and every table of mass one, the single-letter outer
region of `W × reverse(W)` contains `(ω, ω)` with `ω = Σ_b g(m_b) - Σ_a g(m_a)`, where
`g = H(Y₁) - H(Y₂)`. -/
theorem outer_reversal {A : DMC X Y} {B : DMC X Z} {m : V₁ → V₂ → X → ℝ} (hm : ∀ a b, 0 ≤ m a b)
    (h1 : tmass m = 1) (h0 : 0 ≤ D2 (gam A B) m - D1 (gam A B) m) :
    (D2 (gam A B) m - D1 (gam A B) m, D2 (gam A B) m - D1 (gam A B) m) ∈
      OuterH (prodCh A B) (prodCh B A) := by
  obtain ⟨t0, t1, t2, t3⟩ := D_ten (G := gam A B) (G' := gam B A)
    (H := gam (prodCh A B) (prodCh B A)) (fun v w hv hw => gam_ten A B B A hv hw) hm
    (m' := fun b a => m a b) (fun b a => hm a b)
  obtain ⟨n0, n1, n2, n3⟩ := D_neg (gam A B) (gam B A) (gam_swap A B) m
  have s0 := (D0_swap (gam B A) m).trans n0
  have s1 := (D1_swap (gam B A) m).trans n2
  have s2 := (D2_swap (gam B A) m).trans n1
  have s3 := (D3_swap (gam B A) m).trans n3
  have tm := (tmass_swap m).trans h1
  rw [tm, h1, s0] at t0
  rw [tm, h1, s1] at t1
  rw [tm, h1, s2] at t2
  rw [tm, h1, s3] at t3
  refine ⟨h0, h0, Unit, V₁ × V₂, V₂ × V₁, inferInstance, inferInstance, inferInstance,
    fun _ a b => ten (m a.1 b.1) (m b.2 a.2), fun _ a b => ten_nonneg (hm _ _) (hm _ _), ?_, ?_, ?_,
    ?_, ?_⟩
  · have := (rate_ten A B B A hm (m' := fun b a => m a b) (fun b a => hm a b)).2.2
    rw [(tmass_swap m).trans h1, h1, one_mul] at this
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact this
  all_goals
    simp only [Finset.univ_unique, Finset.sum_singleton, relax1, relax2]
    first
      | (rw [t0, t1]; linarith)
      | (rw [t2, t3]; linarith)
      | (rw [t2, t0]; linarith)
      | (rw [t3, t1]; linarith)

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
