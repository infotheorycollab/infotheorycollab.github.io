import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Binary

/-!
Statements of four printed clauses in the notation of information quantities: the product identity
for arbitrary random variables, the single-letter formula of the sum rate of a fiber-less-noisy
channel, the maximizer for the binary skew-symmetric channel, and the explicit secrecy capacity of
receiver 1 for the erasure/symmetric pair. None of them uses the cited coding theorem.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge

/-! ### The product identity for random variables -/

section Identity
variable {Ω A₁ A₂ B₁ B₂ B₁' B₂' : Type} [Fintype Ω] [Fintype A₁] [Fintype A₂] [Fintype B₁]
  [Fintype B₂] [Fintype B₁'] [Fintype B₂']

/-- **Lemma 1(a).** For random variables `V₁, V₂, Y₁, Y₂` on one probability space,
`I(V₁;Y₁) - I(V₁;V₂,Y₂) = I(V₁;Y₁|V₂) - I(V₁;Y₂|V₂) - I(V₁;V₂|Y₁)` and
`I(V₂;Y₂) - I(V₂;V₁,Y₁) = I(V₂;Y₂) - I(V₂;Y₁) - I(V₁;V₂|Y₁)`. -/
theorem inner_eq_relaxed_sub_penalty (J : ProbDist Ω) (V₁ : Ω → A₁) (V₂ : Ω → A₂) (Y₁ : Ω → B₁)
    (Y₂ : Ω → B₂) :
    minf J V₁ Y₁ - minf J V₁ (fun t => (V₂ t, Y₂ t)) =
      cmi J V₁ Y₁ V₂ - cmi J V₁ Y₂ V₂ - cmi J V₁ V₂ Y₁ ∧
    minf J V₂ Y₂ - minf J V₂ (fun t => (V₁ t, Y₁ t)) =
      minf J V₂ Y₂ - minf J V₂ Y₁ - cmi J V₁ V₂ Y₁ := by
  simp only [minf_eq, cmi_eq]
  have a1 := Hf_congr J (fun t => (Y₂ t, V₂ t)) (fun t => (V₂ t, Y₂ t)) (by intro s t; simp; tauto)
  have a2 := Hf_congr J (fun t => (V₁ t, Y₂ t, V₂ t)) (fun t => (V₁ t, V₂ t, Y₂ t))
    (by intro s t; simp; tauto)
  have a3 := Hf_congr J (fun t => (Y₁ t, V₂ t)) (fun t => (V₂ t, Y₁ t)) (by intro s t; simp; tauto)
  have a4 := Hf_congr J (fun t => (V₁ t, Y₁ t, V₂ t)) (fun t => (V₁ t, V₂ t, Y₁ t))
    (by intro s t; simp; tauto)
  have a5 := Hf_congr J (fun t => (V₂ t, V₁ t, Y₁ t)) (fun t => (V₁ t, V₂ t, Y₁ t))
    (by intro s t; simp; tauto)
  constructor <;> linarith

/-- **Lemma 1(b).** For random variables `V₁, V₂, Y₁, Y₁', Y₂, Y₂'` on one probability space the
inner pair at the outputs `(Y₁,Y₁')`, `(Y₂,Y₂')` is the relaxed pair at `(Y₁,Y₂)` given `Y₂'` plus
the inner pair at `(Y₁',Y₂')` given `Y₁`. -/
theorem product_identity (J : ProbDist Ω) (V₁ : Ω → A₁) (V₂ : Ω → A₂) (Y₁ : Ω → B₁) (Y₂ : Ω → B₂)
    (Y₁' : Ω → B₁') (Y₂' : Ω → B₂') :
    minf J V₁ (fun t => (Y₁ t, Y₁' t)) - minf J V₁ (fun t => (V₂ t, Y₂ t, Y₂' t)) =
      (cmi J V₁ Y₁ (fun t => (V₂ t, Y₂' t)) - cmi J V₁ Y₂ (fun t => (V₂ t, Y₂' t))) +
      (cmi J V₁ Y₁' Y₁ - cmi J V₁ (fun t => (V₂ t, Y₂' t)) Y₁) ∧
    minf J V₂ (fun t => (Y₂ t, Y₂' t)) - minf J V₂ (fun t => (V₁ t, Y₁ t, Y₁' t)) =
      (cmi J V₂ Y₂ Y₂' - cmi J V₂ Y₁ Y₂') +
      (cmi J V₂ Y₂' Y₁ - cmi J V₂ (fun t => (V₁ t, Y₁' t)) Y₁) := by
  simp only [minf_eq, cmi_eq]
  have a1 := Hf_congr J (fun t => (Y₁' t, Y₁ t)) (fun t => (Y₁ t, Y₁' t)) (by intro s t; simp; tauto)
  have a2 := Hf_congr J (fun t => (V₁ t, Y₁' t, Y₁ t)) (fun t => (V₁ t, Y₁ t, Y₁' t))
    (by intro s t; simp; tauto)
  have a3 := Hf_congr J (fun t => (Y₂ t, V₂ t, Y₂' t)) (fun t => (V₂ t, Y₂ t, Y₂' t))
    (by intro s t; simp; tauto)
  have a4 := Hf_congr J (fun t => (V₁ t, Y₂ t, V₂ t, Y₂' t)) (fun t => (V₁ t, V₂ t, Y₂ t, Y₂' t))
    (by intro s t; simp; tauto)
  have a5 := Hf_congr J (fun t => (Y₁ t, V₂ t, Y₂' t)) (fun t => ((V₂ t, Y₂' t), Y₁ t))
    (by intro s t; simp; tauto)
  have a6 := Hf_congr J (fun t => (V₁ t, Y₁ t, V₂ t, Y₂' t)) (fun t => (V₁ t, (V₂ t, Y₂' t), Y₁ t))
    (by intro s t; simp; tauto)
  have b1 := Hf_congr J (fun t => (Y₁ t, Y₂' t)) (fun t => (Y₂' t, Y₁ t)) (by intro s t; simp; tauto)
  have b2 := Hf_congr J (fun t => (V₂ t, Y₁ t, Y₂' t)) (fun t => (V₂ t, Y₂' t, Y₁ t))
    (by intro s t; simp; tauto)
  have b3 := Hf_congr J (fun t => ((V₁ t, Y₁' t), Y₁ t)) (fun t => (V₁ t, Y₁ t, Y₁' t))
    (by intro s t; simp; tauto)
  have b4 := Hf_congr J (fun t => (V₂ t, (V₁ t, Y₁' t), Y₁ t)) (fun t => (V₂ t, V₁ t, Y₁ t, Y₁' t))
    (by intro s t; simp; tauto)
  constructor <;> linarith

end Identity

/-! ### The sum rate of a fiber-less-noisy channel -/

section Fiber
variable {X Y₁ Y₂ S V : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype S] [Fintype V]

/-- Joint law of `(V, X, (Y₁, Y₂))`. -/
def auxLaw (P : ProbDist (V × X)) (W : BroadcastChannel X Y₁ Y₂) : ProbDist (V × X × (Y₁ × Y₂)) where
  pmf := fun t => P.pmf (t.1, t.2.1) * W.trans t.2.1 t.2.2
  nonneg := fun t => mul_nonneg (P.nonneg _) (W.nonneg _ _)
  sum_one := by
    have := P.sum_one
    simp only [Fintype.sum_prod_type (α₁ := V), Fintype.sum_prod_type (α₁ := X)] at this ⊢
    simpa only [← Finset.mul_sum, W.sum_one, mul_one] using this

/-- `H(f(X)|Y₂,V) + I(V;Y₂) - I(V;Y₁)` for the joint law of `(V, X, Y₁, Y₂)`. -/
def fiberSumRate (W : BroadcastChannel X Y₁ Y₂) (f : X → S) (P : ProbDist (V × X)) : ℝ :=
  condEntropy ((auxLaw P W).map fun t => (f t.2.1, (t.2.2.2, t.1)))
    + minf (auxLaw P W) (fun t => t.1) (fun t => t.2.2.2)
    - minf (auxLaw P W) (fun t => t.1) (fun t => t.2.2.1)

variable {W : BroadcastChannel X Y₁ Y₂} {f : X → S} {g : Y₁ → S}

lemma fiberSumRate_eq (h : FiberLessNoisy W f g) (P : ProbDist (V × X)) :
    fiberSumRate W f P = capVal W f fun v x => P.pmf (v, x) := by
  classical
  let P0 : ProbDist (Unit × Unit × V × X) :=
    { pmf := fun t => P.pmf (t.2.2.1, t.2.2.2)
      nonneg := fun t => P.nonneg _
      sum_one := by
        have := P.sum_one
        rw [Fintype.sum_prod_type] at this
        simpa [Fintype.sum_prod_type] using this }
  have ht : tab P0 () () = fun v x => P.pmf (v, x) := rfl
  have hl : auxLaw P W = (law1 P0 W).map fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2) := by
    refine ProbDist_ext fun ⟨v, x, y⟩ => ?_
    simp only [ProbDist.map, law1, auxLaw, P0]
    rw [Finset.sum_eq_single ((), (), v, x, y)]
    · simp
    · rintro ⟨⟨⟩, ⟨⟩, v', x', y'⟩ _ hne
      rw [if_neg]
      intro he
      simp only [Prod.mk.injEq] at he
      exact hne (by rw [he.1, he.2.1, he.2.2])
    · simp
  have r1 := fiber_rate1 h P0
  obtain ⟨_, _, _, _, r2, _⟩ := law_values P0 W
  simp only [Finset.univ_unique, Finset.sum_singleton] at r1 r2
  have hp := pen_fibTab h fun v x => P.pmf (v, x)
  have c1 : condEntropy ((auxLaw P W).map fun t => (f t.2.1, (t.2.2.2, t.1))) =
      rate1 (marg1 W) (marg2 W) (fibTab f fun v x => P.pmf (v, x)) := by
    refine Eq.trans ?_ r1
    rw [condEntropy_map, condEntropy_map, hl, Hf_map, Hf_map]
    congr 1 <;> exact Hf_congr _ _ _ (by intro s t; simp)
  have c2 : minf (auxLaw P W) (fun t => t.1) (fun t => t.2.2.2)
      - minf (auxLaw P W) (fun t => t.1) (fun t => t.2.2.1) =
      rate2 (marg1 W) (marg2 W) (fibTab f fun v x => P.pmf (v, x)) := by
    have e2 : rate2 (marg1 W) (marg2 W) (fibTab f fun v x => P.pmf (v, x)) =
        relax2 (marg1 W) (marg2 W) (tab P0 ()) := by
      have := (fiber_step h (m := tab P0 ()) (tab_nonneg P0 ())).2.2
      simp only [Finset.univ_unique, Finset.sum_singleton] at this
      exact this.symm
    have z : ∀ {C : Type} [Fintype C] (q : Unit × Unit × V × X × (Y₁ × Y₂) → C),
        cmi (law1 P0 W) (fun t => t.2.2.1) q (fun t => t.1) =
          minf (law1 P0 W) (fun t => t.2.2.1) q := by
      intro C _ q
      have k1 := Hf_congr (law1 P0 W) (fun t => (t.2.2.1, t.1)) (fun t => t.2.2.1)
        (by intro s t; simp)
      have k2 := Hf_congr (law1 P0 W) (fun t => (q t, t.1)) q (by intro s t; simp)
      have k3 := Hf_congr (law1 P0 W) (fun t => (t.2.2.1, q t, t.1)) (fun t => (t.2.2.1, q t))
        (by intro s t; simp)
      rw [cmi_eq, minf_eq, k1, k2, k3]
      have : Hf (law1 P0 W) (fun t => t.1) = 0 := by
        refine le_antisymm ?_ (shannonEntropy_nonneg _)
        have := shannonEntropy_le_log2_card ((law1 P0 W).map fun t => t.1)
        simpa [Hf, log2] using this
      rw [this]; ring
    rw [e2]
    rw [hl, minf_map, minf_map]
    refine Eq.trans ?_ r2
    unfold iV2Y2 iV2Y1
    rw [z, z]; rfl
  unfold fiberSumRate capVal
  rw [← c1, ← c2]; ring

/-- **Theorem 1(b)** in information quantities: the largest sum rate of the inner bound is the
attained maximum of `H(f(X)|Y₂,V) + I(V;Y₂) - I(V;Y₁)`, and `|X| + 2` values of `V` suffice. -/
theorem fiber_sum_formula [Nonempty X] (h : FiberLessNoisy W f g) :
    ∃ P : ProbDist (Fin (Fintype.card X + 2) × X),
      (∀ (V' : Type) [Fintype V'] (P' : ProbDist (V' × X)), fiberSumRate W f P' ≤ fiberSumRate W f P) ∧
      IsGreatest (sumRates (lmsyInner W)) (fiberSumRate W f P) := by
  obtain ⟨n, hn, h1, hmax, hg⟩ := fiber_sum h
  let P : ProbDist (Fin (Fintype.card X + 2) × X) := famLaw n hn h1
  have e : fiberSumRate W f P = capVal W f n := fiberSumRate_eq h P
  refine ⟨P, fun V' _ P' => ?_, ?_⟩
  · rw [e, fiberSumRate_eq h]
    refine hmax V' _ (fun v x => P'.nonneg _) ?_
    have := P'.sum_one; rwa [Fintype.sum_prod_type] at this
  · rw [e, lmsyInner_eq]; exact hg

end Fiber

/-! ### Explicit maximizers -/

/-- **Theorem 5, maximizer.** For `q = 1/2` the ratio `g(t)/(1-t)` on `[0, 1/2]` is largest at
`t = 1/5`, with value `5/2 - (3/2) log₂ 3`. -/
theorem bssc_half_argmax :
    skN (1 / 2) (1 / 5) / Real.log 2 / (1 - 1 / 5) = 5 / 2 - 3 / 2 * log2 3 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      skN (1 / 2) t / Real.log 2 / (1 - t) ≤ 5 / 2 - 3 / 2 * log2 3 := by
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have val : (5 / 2 * Real.log 2 - 3 / 2 * Real.log 3) / Real.log 2 = 5 / 2 - 3 / 2 * log2 3 := by
    unfold log2; field_simp
  obtain ⟨a, b⟩ := skN_half_argmax
  refine ⟨by rw [div_right_comm, a, val], fun t ht => ?_⟩
  rw [div_right_comm, ← val]
  exact div_le_div_of_nonneg_right (b t ht) l2.le

/-- **Theorem 7, formula for `C₁`.** For `0 < p < 1/2` and `ε ≤ h(p)`,
`C₁ = max_x (1-ε) h(x) - h(p + (1-2p) x) + h(p)`. -/
theorem erasure_symmetric_cs1 {W : BroadcastChannel Bool (Option Bool) Bool} {ε p : ℝ}
    (h : IsErasureSymmetric W ε p) (p0 : 0 < p) (p1 : p < 1 / 2) (h2 : ε ≤ binaryEntropy p) :
    IsGreatest ((fun x => (1 - ε) * binaryEntropy x - binaryEntropy (p + (1 - 2 * p) * x)
      + binaryEntropy p) '' Set.Icc 0 1) (cs1 W) := by
  have mc : MoreCapable W := by
    rcases le_or_gt ε (4 * p * (1 - p)) with k | k
    · exact (erasure_symmetric_less_noisy_caps h p0 p1 k).1
    · exact (erasure_symmetric_caps h p0 p1 k h2).1
  have m := (moreCapable_caps mc).1
  rw [(es_isDiff h).range] at m
  have be : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → binaryEntropy x = Real.binEntropy x / Real.log 2 :=
    fun h0 h1 => be_eq h0 h1
  convert m using 1
  refine Set.image_congr fun x hx => ?_
  have r0 : 0 ≤ p + (1 - 2 * p) * x := by nlinarith [hx.1, hx.2]
  have r1 : p + (1 - 2 * p) * x ≤ 1 := by nlinarith [hx.1, hx.2]
  rw [be hx.1 hx.2, be r0 r1, be p0.le (by linarith)]
  unfold ebN; ring

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
