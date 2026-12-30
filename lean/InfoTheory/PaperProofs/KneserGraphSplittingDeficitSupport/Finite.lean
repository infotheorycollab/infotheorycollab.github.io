import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.RandomEmbed

/-!
# Lemma 1 (colour-class rank lifting) and Theorem 5 (finite witnesses)

* `rankLiftEmbedding`: an induced `J ↪ KG(n₀,k₀)` with a proper `c`-colouring lifts to
  `KG(n,k)` whenever `k ≥ k₀` and `n ≥ n₀ ⌊k/k₀⌋ + c (k mod k₀)`.
* `circulantEmbedding`: the cyclic translates of `S ⊆ ℤ_n` realise the circulant graph
  `i ~ j ⟺ j - i ∉ S - S` inside `KG(n,|S|)`.
* The finite witnesses of Theorem 5: the embeddings, translate distinctness and colourings are
  checked here by `decide`; the independence and clique numbers of the cyclic witnesses are
  exact finite computations certified separately (they enter as hypotheses `hα`, `hω`).  For
  `Paley(17)` every ingredient is proved here.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity (KneserVertices kneserGraph)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

/-! ## Lemma 1 -/

section Lift

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The lifted label set: `q` copies of `A_v` and one colour label in each of `r` blocks. -/
def liftLabels {n₀ k₀ k c : ℕ} (A : W → Finset (Fin n₀)) (γ : W → Fin c) (v : W) :
    Finset ((Fin (k / k₀) × Fin n₀) ⊕ (Fin (k % k₀) × Fin c)) :=
  ((Finset.univ : Finset (Fin (k / k₀))) ×ˢ A v).disjSum
    ((Finset.univ : Finset (Fin (k % k₀))) ×ˢ {γ v})

/-- **Lemma 1 (colour-class rank lifting).** -/
noncomputable def rankLiftEmbedding {J : SimpleGraph W} {n₀ k₀ n k c : ℕ} (hk₀ : 0 < k₀)
    (hkk : k₀ ≤ k) (e : InducedEmbedding J (kneserGraph n₀ k₀)) (γ : J.Coloring (Fin c))
    (hn : n₀ * (k / k₀) + c * (k % k₀) ≤ n) : InducedEmbedding J (kneserGraph n k) :=
  have hq : 0 < k / k₀ := Nat.div_pos hkk hk₀
  have hq' : (Finset.univ : Finset (Fin (k / k₀))).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hq⟩⟩
  kneserEmbeddingOfRep (by omega)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; linarith)
    (liftLabels (k₀ := k₀) (k := k) (fun v => (e.toFun v).val) γ)
    (by
      intro v
      simp only [liftLabels, Finset.card_disjSum, Finset.card_product, Finset.card_univ,
        Fintype.card_fin, Finset.card_singleton, (e.toFun v).property, mul_one]
      rw [mul_comm]; exact Nat.div_add_mod k k₀)
    (by
      intro u v h
      apply e.inj
      apply Subtype.ext
      have key : ∀ x y : W, liftLabels (k₀ := k₀) (k := k) (fun v => (e.toFun v).val) γ x =
          liftLabels (k₀ := k₀) (k := k) (fun v => (e.toFun v).val) γ y →
          (e.toFun x).val ⊆ (e.toFun y).val := by
        intro x y hxy a ha
        have hm : Sum.inl (⟨0, hq⟩, a) ∈ liftLabels (k₀ := k₀) (k := k) (fun v => (e.toFun v).val) γ x := by
          simp [liftLabels, ha]
        rw [hxy] at hm
        simpa [liftLabels] using hm
      exact Finset.Subset.antisymm (key u v h) (key v u h.symm))
    (by
      intro u v
      simp only [liftLabels, disjoint_disjSum_iff, Finset.disjoint_product,
        Finset.disjoint_singleton, Finset.disjoint_self_iff_empty, Finset.univ_eq_empty_iff]
      have hfalse : ¬ IsEmpty (Fin (k / k₀)) := fun h => h.elim ⟨0, hq⟩
      simp only [hfalse, false_or]
      rw [e.adj_iff, kneser_adj_iff hk₀]
      constructor
      · intro h
        refine ⟨h, Or.inr ?_⟩
        exact γ.valid ((e.adj_iff u v).2 ((kneser_adj_iff hk₀ _ _).2 h))
      · exact fun h => h.1)

/-- Under `c ≥ 2` the lift threshold forces `n ≥ 2k`. -/
theorem two_mul_le_of_lift {n₀ k₀ k c : ℕ} (hk₀ : 2 * k₀ ≤ n₀) (hc : 2 ≤ c) :
    2 * k ≤ n₀ * (k / k₀) + c * (k % k₀) := by
  have h := Nat.div_add_mod k k₀
  nlinarith [Nat.zero_le (k / k₀), Nat.zero_le (k % k₀)]

/-- **Lemma 1, imperfection-ratio form.** -/
theorem impRatio_le_of_lift {J : SimpleGraph W} {n₀ k₀ n k c : ℕ} (hk₀ : 0 < k₀)
    (hkk : k₀ ≤ k) (e : InducedEmbedding J (kneserGraph n₀ k₀)) (γ : J.Coloring (Fin c))
    (hn : n₀ * (k / k₀) + c * (k % k₀) ≤ n) :
    impRatio J ≤ impRatio (kneserGraph n k) :=
  impRatio_le_of_embedding (rankLiftEmbedding hk₀ hkk e γ hn)

end Lift

/-! ## Colourings versus independence -/

theorem card_le_colors_mul {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V}
    {c a : ℕ} (γ : J.Coloring (Fin c)) (hα : ∀ T : Finset V, IsIndepSet J T → T.card ≤ a) :
    Fintype.card V ≤ c * a := by
  classical
  have h : ∑ i : Fin c, (Finset.univ.filter fun v => γ v = i).card = Fintype.card V := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ (γ v)), Finset.card_univ]
  rw [← h]
  calc ∑ i : Fin c, (Finset.univ.filter fun v => γ v = i).card ≤ ∑ _i : Fin c, a :=
        Finset.sum_le_sum fun i _ => hα _ (by
          intro x hx y hy hxy
          have := γ.valid hxy
          rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2] at this
          exact this rfl)
    _ = c * a := by simp

/-! ## Cyclic translates -/

section Circulant

variable {n : ℕ} [NeZero n]

/-- The difference set `S - S`. -/
def diffSet (S : Finset (ZMod n)) : Finset (ZMod n) := (S ×ˢ S).image fun p => p.1 - p.2

theorem diffSet_neg {S : Finset (ZMod n)} {d : ZMod n} (h : d ∈ diffSet S) : -d ∈ diffSet S := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 h
  exact Finset.mem_image.2 ⟨⟨b, a⟩, by simpa [and_comm] using hab, by simp⟩

/-- The circulant graph `i ~ j ⟺ i ≠ j ∧ j - i ∉ S - S`. -/
def circulant (S : Finset (ZMod n)) : SimpleGraph (ZMod n) where
  Adj i j := i ≠ j ∧ j - i ∉ diffSet S
  symm := ⟨fun i j h => ⟨h.1.symm, fun hd => h.2 (by
    have := diffSet_neg hd; rwa [neg_sub] at this)⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance (S : Finset (ZMod n)) : DecidableRel (circulant S).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ j - i ∉ diffSet S))

/-- The translate `S + j`. -/
def translate (S : Finset (ZMod n)) (j : ZMod n) : Finset (ZMod n) := S.image (· + j)

theorem disjoint_translate_iff (S : Finset (ZMod n)) (i j : ZMod n) :
    Disjoint (translate S i) (translate S j) ↔ j - i ∉ diffSet S := by
  rw [Finset.disjoint_left]
  constructor
  · intro h hd
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.1 hd
    simp only [Finset.mem_product] at hab he
    refine h (Finset.mem_image.2 ⟨a, hab.1, rfl⟩) (Finset.mem_image.2 ⟨b, hab.2, ?_⟩)
    linear_combination (-1 : ZMod n) * he
  · intro h x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.1 hy
    exact h (Finset.mem_image.2 ⟨⟨a, b⟩, Finset.mem_product.2 ⟨ha, hb⟩, by
      simp only; linear_combination (-1 : ZMod n) * hb'⟩)

/-- **Cyclic-translate embedding** `J_S ↪ KG(n,k)`. -/
noncomputable def circulantEmbedding {k : ℕ} (S : Finset (ZMod n)) (hk : 0 < k)
    (hS : S.card = k) (hinj : Function.Injective (translate S)) :
    InducedEmbedding (circulant S) (kneserGraph n k) :=
  kneserEmbeddingOfRep (β := ZMod n) hk (by rw [ZMod.card]) (translate S)
    (fun j => by rw [translate, Finset.card_image_of_injective _ (add_left_injective j), hS])
    hinj
    (by
      intro i j
      rw [disjoint_translate_iff]
      change (i ≠ j ∧ j - i ∉ diffSet S) ↔ _
      constructor
      · exact And.right
      · intro h
        refine ⟨fun hij => h ?_, h⟩
        subst hij
        rw [sub_self]
        obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.1 (by rw [hS]; exact hk)
        exact Finset.mem_image.2 ⟨⟨a, a⟩, Finset.mem_product.2 ⟨ha, ha⟩, sub_self a⟩)

/-- **Circulant lower bound (eq. (circulant-lb)).** Given `α(J_S) ≤ a` and `ω(J_S) ≤ w`,
`imp(KG(n,k)) ≥ n / (a w)`. -/
theorem circulant_lower_bound {k a w : ℕ} (S : Finset (ZMod n)) (hk : 0 < k) (hS : S.card = k)
    (hinj : Function.Injective (translate S)) (ha : 0 < a) (hw : 0 < w)
    (hα : ∀ T : Finset (ZMod n), IsIndepSet (circulant S) T → T.card ≤ a)
    (hω : ∀ K : Finset (ZMod n), (circulant S).IsClique (K : Set (ZMod n)) → K.card ≤ w) :
    (n : ℝ) / (a * w) ≤ impRatio (circulant S) ∧
      impRatio (circulant S) ≤ impRatio (kneserGraph n k) := by
  refine ⟨?_, impRatio_le_of_embedding (circulantEmbedding S hk hS hinj)⟩
  have h := card_div_le_impRatio (circulant S) (a := (a : ℝ)) (w := (w : ℝ))
    (by exact_mod_cast ha) (by exact_mod_cast hw)
    (fun K hK => by exact_mod_cast hω K hK)
    (fun T hT => by
      have : IsIndepSet (circulant S) T := by
        intro x hx y hy hxy
        by_cases h : x = y
        · subst h; exact (circulant S).loopless.irrefl _ hxy
        · exact ((SimpleGraph.compl_adj _ _ _).1 (hT hx hy h)).2 hxy
      exact_mod_cast hα T this)
  rwa [ZMod.card] at h

end Circulant

/-! ## The witnesses of Table II -/

/-- A colouring from a class-index function, checked edge by edge. -/
def coloringOfFun {V : Type*} {G : SimpleGraph V} {c : ℕ} (f : V → Fin c)
    (h : ∀ u v, G.Adj u v → f u ≠ f v) : G.Coloring (Fin c) :=
  SimpleGraph.Coloring.mk f fun {u v} huv => h u v huv

section Witnesses

/-- The cyclic witnesses `(n, S)` of Table II. -/
def S11 : Finset (ZMod 11) := {0, 1, 3}
def S13a : Finset (ZMod 13) := {0, 1, 4}
def S18 : Finset (ZMod 18) := {0, 1, 4}
def S19 : Finset (ZMod 19) := {0, 1, 8}
def S12 : Finset (ZMod 12) := {0, 1, 5, 6}
def S13b : Finset (ZMod 13) := {0, 2, 6, 9}
def S21 : Finset (ZMod 21) := {0, 1, 3, 8}
def S31 : Finset (ZMod 31) := {0, 1, 5, 25}
def S40 : Finset (ZMod 40) := {0, 3, 6, 10, 24}
def S41 : Finset (ZMod 41) := {0, 1, 10, 16, 18, 37}

theorem translates_injective :
    Function.Injective (translate S11) ∧ Function.Injective (translate S13a) ∧
    Function.Injective (translate S18) ∧ Function.Injective (translate S19) ∧
    Function.Injective (translate S12) ∧ Function.Injective (translate S13b) ∧
    Function.Injective (translate S21) ∧ Function.Injective (translate S31) ∧
    Function.Injective (translate S40) ∧ Function.Injective (translate S41) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro a b h
    revert a b
    decide

/-- The colour classes of Appendix B, as class-index functions. -/
def col19 : ZMod 19 → Fin 7 :=
  ![0, 1, 1, 2, 3, 4, 5, 0, 0, 1, 6, 6, 4, 4, 2, 2, 3, 5, 5]
def col21 : ZMod 21 → Fin 6 :=
  ![0, 1, 0, 0, 1, 0, 1, 4, 2, 2, 2, 2, 4, 3, 5, 3, 5, 5, 3, 5, 1]
def col31 : ZMod 31 → Fin 8 :=
  ![0, 0, 1, 2, 4, 0, 0, 3, 3, 4, 4, 5, 5, 3, 3, 4, 5, 5, 6, 6, 7, 7, 1, 2, 6, 7, 7, 1, 1, 2, 2]
def col40 : ZMod 40 → Fin 8 :=
  ![0, 1, 2, 3, 0, 1, 3, 7, 1, 3, 5, 1, 4, 3, 5, 4, 2, 5, 4, 6, 5, 7, 4, 6, 5, 7, 6, 1, 7, 6,
    0, 7, 2, 6, 0, 2, 4, 0, 2, 3]
def col41 : ZMod 41 → Fin 5 :=
  ![0, 2, 4, 1, 4, 2, 0, 1, 4, 3, 0, 1, 1, 1, 0, 0, 0, 3, 3, 3, 2, 2, 2, 4, 4, 4, 2, 3, 1, 1,
    1, 0, 0, 0, 1, 3, 2, 0, 1, 4, 2]
def colPaley : ZMod 17 → Fin 6 :=
  ![0, 0, 3, 1, 1, 4, 2, 2, 5, 0, 3, 3, 1, 4, 4, 2, 5]

theorem col19_valid : ∀ u v, (circulant S19).Adj u v → col19 u ≠ col19 v := by decide
theorem col21_valid : ∀ u v, (circulant S21).Adj u v → col21 u ≠ col21 v := by decide
theorem col31_valid : ∀ u v, (circulant S31).Adj u v → col31 u ≠ col31 v := by decide
theorem col40_valid : ∀ u v, (circulant S40).Adj u v → col40 u ≠ col40 v := by decide
theorem col41_valid : ∀ u v, (circulant S41).Adj u v → col41 u ≠ col41 v := by decide
theorem colPaley_valid : ∀ u v, paleyNR.Adj u v → colPaley u ≠ colPaley v := by decide

/-- `ω(Paley(17)) ≤ 3`, by self-complementarity. -/
theorem paleyNR_clique_le (K : Finset (ZMod 17)) (hK : paleyNR.IsClique (K : Set (ZMod 17))) :
    K.card ≤ 3 := by
  classical
  have hind : IsIndepSet paleyNR (K.image paleyNRSelfCompl) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    by_cases hab : a = b
    · subst hab; exact paleyNR.loopless.irrefl _ hxy
    · have h1 := (paleyNRSelfCompl.map_adj_iff).2 (hK ha hb hab)
      exact ((SimpleGraph.compl_adj _ _ _).1 h1).2 hxy
  have := card_le_indepNumber hind
  rw [Finset.card_image_of_injective _ paleyNRSelfCompl.injective] at this
  exact this.trans indepNumber_paleyNR_le

/-- **Theorem 5, item 4 (Paley(17) lift).** For every `k ≥ 5` and
`n ≥ 29 ⌊k/5⌋ + 6 (k mod 5)`, `imp(KG(n,k)) ≥ 17/9`. -/
theorem paley_lift {n k : ℕ} (hk : 5 ≤ k) (hn : 29 * (k / 5) + 6 * (k % 5) ≤ n) :
    (17 : ℝ) / 9 ≤ impRatio (kneserGraph n k) := by
  have h := card_div_le_impRatio paleyNR (a := 3) (w := 3) (by norm_num) (by norm_num)
    (fun K hK => by exact_mod_cast paleyNR_clique_le K hK)
    (fun T hT => by
      have : IsIndepSet paleyNR T := by
        intro x hx y hy hxy
        by_cases h : x = y
        · subst h; exact paleyNR.loopless.irrefl _ hxy
        · exact ((SimpleGraph.compl_adj _ _ _).1 (hT hx hy h)).2 hxy
      have := (card_le_indepNumber this).trans indepNumber_paleyNR_le
      exact_mod_cast this)
  rw [ZMod.card] at h
  norm_num at h
  exact h.trans (impRatio_le_of_lift (by norm_num) hk paleyEmbedding
    (coloringOfFun colPaley colPaley_valid) hn)

/-- **Theorem 5, the cyclic witnesses** (conditional on the certified values of `α`, `ω`).
Each witness gives `imp(KG(n,k)) ≥ n/(αω)`; the colourings of Appendix B are proper, and the
lifts of item 2 and item 3 follow from Lemma 1. -/
theorem cyclic_witness_bound {n k a w : ℕ} [NeZero n] (S : Finset (ZMod n)) (hk : 0 < k)
    (hS : S.card = k) (hinj : Function.Injective (translate S)) (ha : 0 < a) (hw : 0 < w)
    (hα : ∀ T : Finset (ZMod n), IsIndepSet (circulant S) T → T.card ≤ a)
    (hω : ∀ K : Finset (ZMod n), (circulant S).IsClique (K : Set (ZMod n)) → K.card ≤ w) :
    (n : ℝ) / (a * w) ≤ impRatio (kneserGraph n k) := by
  obtain ⟨h1, h2⟩ := circulant_lower_bound S hk hS hinj ha hw hα hω
  exact h1.trans h2

/-- **Theorem 5, item 2.** `KG(40,5)` and its lifts: given `α(J_S) ≤ 5` and `ω(J_S) ≤ 4`
(certified), `imp ≥ 2` for `k ≥ 5`, `n ≥ 40 ⌊k/5⌋ + 8 (k mod 5)`; `χ(J_S) ≤ 8`. -/
theorem kg40_lift (hα : ∀ T : Finset (ZMod 40), IsIndepSet (circulant S40) T → T.card ≤ 5)
    (hω : ∀ K : Finset (ZMod 40), (circulant S40).IsClique (K : Set (ZMod 40)) → K.card ≤ 4)
    {n k : ℕ} (hk : 5 ≤ k) (hn : 40 * (k / 5) + 8 * (k % 5) ≤ n) :
    (2 : ℝ) ≤ impRatio (kneserGraph n k) := by
  obtain ⟨h1, -⟩ := circulant_lower_bound S40 (k := 5) (by norm_num) (by decide)
    translates_injective.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num) hα hω
  have e := impRatio_le_of_lift (by norm_num) hk
    (circulantEmbedding S40 (k := 5) (by norm_num) (by decide)
      translates_injective.2.2.2.2.2.2.2.2.1)
    (coloringOfFun col40 col40_valid) hn
  norm_num at h1
  exact h1.trans e

/-- **Theorem 5, item 3.** `KG(41,6)` and its lifts: given `α(J_S) ≤ 10` and `ω(J_S) ≤ 2`
(certified), `imp ≥ 41/20` for `k ≥ 6`, `n ≥ 41 ⌊k/6⌋ + 5 (k mod 6)`; `χ(J_S) ≤ 5`. -/
theorem kg41_lift (hα : ∀ T : Finset (ZMod 41), IsIndepSet (circulant S41) T → T.card ≤ 10)
    (hω : ∀ K : Finset (ZMod 41), (circulant S41).IsClique (K : Set (ZMod 41)) → K.card ≤ 2)
    {n k : ℕ} (hk : 6 ≤ k) (hn : 41 * (k / 6) + 5 * (k % 6) ≤ n) :
    (41 : ℝ) / 20 ≤ impRatio (kneserGraph n k) := by
  obtain ⟨h1, -⟩ := circulant_lower_bound S41 (k := 6) (by norm_num) (by decide)
    translates_injective.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num) hα hω
  have e := impRatio_le_of_lift (by norm_num) hk
    (circulantEmbedding S41 (k := 6) (by norm_num) (by decide)
      translates_injective.2.2.2.2.2.2.2.2.2)
    (coloringOfFun col41 col41_valid) hn
  norm_num at h1
  exact h1.trans e

/-- The exact chromatic numbers: the colourings above are proper, and `n ≤ χ α` gives the
matching lower bounds `χ ≥ ⌈n/α⌉` from the certified `α`. -/
theorem chromatic_lower_of_alpha {n a c : ℕ} [NeZero n] (S : Finset (ZMod n))
    (hα : ∀ T : Finset (ZMod n), IsIndepSet (circulant S) T → T.card ≤ a)
    (hc : (circulant S).Colorable c) : n ≤ c * a := by
  obtain ⟨γ⟩ := hc
  have := card_le_colors_mul γ hα
  rwa [ZMod.card] at this

end Witnesses

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
