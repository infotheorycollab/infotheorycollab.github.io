import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.Finite

/-!
# Proposition 1(4) (uniform lower bound) and Proposition 2 (baseline exact regimes)

* `uniform_deficit_ge`: `D_J(u_J) ≥ log₂ (|V(J)|/(α(J) ω(J)))`, and `2^{Δ(J)} ≥ 2^{D_J(u_J)}`.
* Proposition 2(1): for `2k ≤ n < 3k`, `imp(KG(n,k)) = n/(2k)`, attained by the uniform law.
* Proposition 2(2): for `n ≥ 5`, `imp(KG(n,2)) = 5/4`, through `KG(n,2)ᶜ ≅ L(K_n)`.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
  (KneserVertices kneserGraph kneser_vertexTransitive fractionalChromatic
    fractionalChromatic_eq_card_div_indepNumber lovaszTheta_relabel)
open InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse (kneserGraph_card kneserGraph_nonempty)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

/-! ## Proposition 1(4) -/

/-- **Proposition 1(4), deficit part.** -/
theorem uniform_deficit_ge (hP : CKLMSPackingAll) {V : Type} [Fintype V] [DecidableEq V]
    [Nonempty V] (J : SimpleGraph V) :
    log2 ((Fintype.card V : ℝ) / (indepNumber J * indepNumber Jᶜ)) ≤
      deficitAt J ProbDist.uniform := by
  have h1 := log2_card_div_le_kornerGraphEntropy (hP V) J
  have h2 := log2_card_div_le_kornerGraphEntropy (hP V) Jᶜ
  unfold deficitAt
  rw [shannonEntropy_uniform]
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have ha : (0 : ℝ) < indepNumber J := by exact_mod_cast one_le_indepNumber J
  have hw : (0 : ℝ) < indepNumber Jᶜ := by exact_mod_cast one_le_indepNumber Jᶜ
  rw [log2_div' hN ha] at h1
  rw [log2_div' hN hw] at h2
  rw [log2_div' hN (mul_pos ha hw), log2_mul' ha hw]
  linarith

/-- **Proposition 1(4), `2^{Δ(J)} ≥ 2^{D_J(u_J)} ≥ |V|/(α ω)`.** -/
theorem uniform_bound_chain (hP : CKLMSPackingAll) (hS : SimonyiImperfectionIdentity)
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (J : SimpleGraph V) :
    (Fintype.card V : ℝ) / (indepNumber J * indepNumber Jᶜ) ≤
        (2 : ℝ) ^ deficitAt J ProbDist.uniform ∧
      (2 : ℝ) ^ deficitAt J ProbDist.uniform ≤ (2 : ℝ) ^ splittingDeficit J := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have ha : (0 : ℝ) < indepNumber J := by exact_mod_cast one_le_indepNumber J
  have hw : (0 : ℝ) < indepNumber Jᶜ := by exact_mod_cast one_le_indepNumber Jᶜ
  constructor
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (uniform_deficit_ge hP J)
    rwa [rpow_log2 (by positivity)] at h
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (deficitAt_le_splittingDeficit hS J _)

/-! ## Proposition 2(1) -/

theorem kneser_has_edge {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) :
    ∃ u v, (kneserGraph n k).Adj u v := by
  refine ⟨kneserBlock 0 (by omega), kneserBlock 1 (by omega), ?_⟩
  rw [kneser_adj_iff hk]
  exact kneserBlock_disjoint _ _ (by norm_num)

theorem fractionalChromatic_kneser {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) :
    fractionalChromatic (kneserGraph n k) = (n : ℝ) / k := by
  have := kneserGraph_nonempty (n := n) (k := k) (by omega)
  rw [fractionalChromatic_eq_card_div_indepNumber (kneser_vertexTransitive n k),
    indepNumber_kneser hk hn, kneserGraph_card]
  have hα : (0 : ℝ) < (n - 1).choose (k - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_eq_div_iff hα.ne' hkR.ne']
  exact_mod_cast (mul_choose_pred (by omega) hk).symm

/-- **Proposition 2(1).** For `2k ≤ n < 3k`, `imp(KG(n,k)) = n/(2k)`, and the uniform law
attains `Δ`: `D_{KG(n,k)}(u) = log₂ (n/(2k))`. -/
theorem baseline_triangle_free (hGM : GMFractionalBound) (hP : CKLMSPackingAll) {n k : ℕ}
    (hk : 0 < k) (hn : 2 * k ≤ n) (hn3 : n < 3 * k) :
    impRatio (kneserGraph n k) = (n : ℝ) / (2 * k) ∧
      ∀ [Nonempty (KneserVertices n k)],
        deficitAt (kneserGraph n k) ProbDist.uniform = log2 ((n : ℝ) / (2 * k)) := by
  have hq : n / k = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨le_antisymm ?_ ?_, fun {_} => ?_⟩
  · have h := hGM _ (kneserGraph n k) (kneser_has_edge hk hn)
    rw [fractionalChromatic_kneser hk hn] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  · have hα : (0 : ℝ) < (n - 1).choose (k - 1) := by exact_mod_cast Nat.choose_pos (by omega)
    have h := card_div_le_impRatio (kneserGraph n k) (a := ((n - 1).choose (k - 1) : ℝ))
      (w := 2) hα (by norm_num)
      (fun K hK => by
        have : IsIndepSet (kneserGraph n k)ᶜ K := by
          intro x hx y hy hxy
          have hne : x ≠ y := (kneserGraph n k)ᶜ.ne_of_adj hxy
          exact ((SimpleGraph.compl_adj _ _ _).1 hxy).2 (hK hx hy hne)
        have := card_le_indepNumber this
        rw [indepNumber_kneser_compl hk, hq] at this
        exact_mod_cast this)
      (fun S hS => by
        have : IsIndepSet (kneserGraph n k) S := by
          intro x hx y hy hxy
          have hne : x ≠ y := (kneserGraph n k).ne_of_adj hxy
          exact ((SimpleGraph.compl_adj _ _ _).1 (hS hx hy hne)).2 hxy
        have := card_le_indepNumber this
        rw [indepNumber_kneser hk hn] at this
        exact_mod_cast this)
    rw [kneserGraph_card] at h
    refine le_trans (le_of_eq ?_) h
    have hid : ((n.choose k : ℕ) : ℝ) = (n : ℝ) / k * ((n - 1).choose (k - 1) : ℕ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hkR.ne']
      exact_mod_cast (mul_choose_pred (by omega) hk).symm
    rw [hid]
    field_simp
  · rw [uniform_deficit_eq hP hk hn, hq]
    push_cast; ring_nf

/-! ## Proposition 2(2) -/

/-- The edge `e` of `K_n`, as a 2-subset. -/
def edgeToPair {n : ℕ} (e : (⊤ : SimpleGraph (Fin n)).edgeSet) : KneserVertices n 2 :=
  ⟨(e.val).toFinset, Sym2.card_toFinset_of_not_isDiag _
    (SimpleGraph.not_isDiag_of_mem_edgeSet _ e.property)⟩

theorem edgeToPair_injective {n : ℕ} : Function.Injective (edgeToPair (n := n)) := by
  intro e f h
  apply Subtype.ext
  apply Sym2.ext
  intro x
  have := congrArg (fun s : KneserVertices n 2 => x ∈ s.val) h
  simpa [edgeToPair, Sym2.mem_toFinset] using this

theorem edgeToPair_surjective {n : ℕ} : Function.Surjective (edgeToPair (n := n)) := by
  intro s
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s.property
  refine ⟨⟨s(a, b), by simpa using hab⟩, Subtype.ext ?_⟩
  simp only [edgeToPair]
  rw [hs]
  ext x
  simp [Sym2.mem_toFinset, Sym2.mem_iff]

/-- `L(K_n) ≅ KG(n,2)ᶜ`. -/
noncomputable def lineGraphIso (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).lineGraph ≃g (kneserGraph n 2)ᶜ where
  toEquiv := Equiv.ofBijective _ ⟨edgeToPair_injective, edgeToPair_surjective⟩
  map_rel_iff' := by
    intro e f
    change (kneserGraph n 2)ᶜ.Adj (edgeToPair e) (edgeToPair f) ↔ _
    rw [SimpleGraph.compl_adj, SimpleGraph.lineGraph_adj_iff_exists,
      edgeToPair_injective.ne_iff]
    change (e ≠ f ∧ ¬(edgeToPair e ≠ edgeToPair f ∧ Disjoint _ _)) ↔ _
    rw [edgeToPair_injective.ne_iff]
    constructor
    · rintro ⟨hne, hd⟩
      refine ⟨hne, ?_⟩
      have : ¬ Disjoint (edgeToPair e).val (edgeToPair f).val := fun h => hd ⟨hne, h⟩
      obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.1 this
      exact ⟨x, Sym2.mem_toFinset.1 hx1, Sym2.mem_toFinset.1 hx2⟩
    · rintro ⟨hne, x, hx1, hx2⟩
      refine ⟨hne, fun ⟨_, hd⟩ => ?_⟩
      have h1 : x ∈ (edgeToPair e).val := Sym2.mem_toFinset.2 hx1
      have h2 : x ∈ (edgeToPair f).val := Sym2.mem_toFinset.2 hx2
      exact Finset.disjoint_left.1 hd h1 h2

/-- `KG(5,2) ↪ KG(n,2)` for `n ≥ 5`. -/
noncomputable def kneser52Embedding {n : ℕ} (hn : 5 ≤ n) :
    InducedEmbedding (kneserGraph 5 2) (kneserGraph n 2) :=
  kneserEmbeddingOfRep (β := Fin 5) (by norm_num) (by simpa using hn) (fun x => x.val)
    (fun x => x.property) (fun x y h => Subtype.ext h) (fun x y => kneser_adj_iff (by norm_num) x y)

/-- `C₅ ↪ L(K_n)` for `n ≥ 5`. -/
noncomputable def c5LineEmbedding {n : ℕ} (hn : 5 ≤ n) :
    InducedEmbedding (cycleGraph 5) (⊤ : SimpleGraph (Fin n)).lineGraph :=
  (InducedEmbedding.ofIso (lineGraphIso n).symm).comp
    (((kneser52Embedding hn).compl.comp c5Embedding.compl).comp
      (InducedEmbedding.ofIso c5SelfCompl))

theorem impRatio_c5_ge : (5 : ℝ) / 4 ≤ impRatio (cycleGraph 5) := by
  have h := card_div_le_impRatio (cycleGraph 5) (a := 2) (w := 2) (by norm_num) (by norm_num)
    (fun K hK => by
      have hind : IsIndepSet (cycleGraph 5) (K.image c5SelfCompl) := by
        intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
        by_cases hab : a = b
        · subst hab; exact (cycleGraph 5).loopless.irrefl _ hxy
        · exact ((SimpleGraph.compl_adj _ _ _).1 ((c5SelfCompl.map_adj_iff).2 (hK ha hb hab))).2 hxy
      have := card_le_indepNumber hind
      rw [Finset.card_image_of_injective _ c5SelfCompl.injective, indepNumber_cycle5] at this
      exact_mod_cast this)
    (fun S hS => by
      have : IsIndepSet (cycleGraph 5) S := by
        intro x hx y hy hxy
        by_cases h : x = y
        · subst h; exact (cycleGraph 5).loopless.irrefl _ hxy
        · exact ((SimpleGraph.compl_adj _ _ _).1 (hS hx hy h)).2 hxy
      have := card_le_indepNumber this
      rw [indepNumber_cycle5] at this
      exact_mod_cast this)
  rw [ZMod.card] at h
  norm_num at h ⊢
  exact h

/-- **Proposition 2(2).** For `n ≥ 5`, `imp(KG(n,2)) = 5/4`. -/
theorem baseline_k2 (hGM : GMLineGraph) {n : ℕ} (hn : 5 ≤ n) :
    impRatio (kneserGraph n 2) = 5 / 4 := by
  apply le_antisymm
  · have h := hGM (Fin n) (⊤ : SimpleGraph (Fin n)) 5 (by decide) le_rfl
      ⟨c5LineEmbedding hn⟩ (fun h _ h5 hlt => absurd hlt (by omega))
    rw [← impRatio_compl]
    have e := impRatio_le_of_embedding (InducedEmbedding.ofIso (lineGraphIso n).symm)
    refine e.trans (le_of_eq ?_)
    convert h using 1
    norm_num
  · have e := impRatio_le_of_embedding ((kneser52Embedding hn).comp c5Embedding)
    exact impRatio_c5_ge.trans e

/-- **Proposition 2, deficit form.** -/
theorem baseline_deficit (hS : SimonyiImperfectionIdentity) (hGM1 : GMFractionalBound)
    (hGM2 : GMLineGraph) (hP : CKLMSPackingAll) :
    (∀ n k : ℕ, 0 < k → 2 * k ≤ n → n < 3 * k →
      splittingDeficit (kneserGraph n k) = log2 ((n : ℝ) / (2 * k)) ∧
        ∀ [Nonempty (KneserVertices n k)],
          deficitAt (kneserGraph n k) ProbDist.uniform = splittingDeficit (kneserGraph n k)) ∧
    ∀ n : ℕ, 5 ≤ n → splittingDeficit (kneserGraph n 2) = log2 (5 / 4) := by
  refine ⟨fun n k hk hn hn3 => ?_, fun n hn => ?_⟩
  · have := kneserGraph_nonempty (n := n) (k := k) (by omega)
    obtain ⟨h1, h2⟩ := baseline_triangle_free hGM1 hP hk hn hn3
    rw [splittingDeficit_eq hS, h1]
    exact ⟨rfl, fun {_} => h2⟩
  · have := kneserGraph_nonempty (n := n) (k := 2) (by omega)
    rw [splittingDeficit_eq hS, baseline_k2 hGM2 hn]

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
