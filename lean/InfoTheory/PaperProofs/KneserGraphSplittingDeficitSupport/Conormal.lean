import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.UpperBound

/-!
# Theorem 4: co-normal powers

If `G ↪ KG(n₀,k₀)` is induced, then the co-normal power `G^{*r} = (Ḡ^{⊠r})ᶜ` embeds in
`KG(n₀^r, k₀^r)` through Cartesian products of the representing sets, and
`imp(KG(n₀^r,k₀^r)) ≥ (|V(G)| / (α(G) ϑ(Ḡ)))^r`.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity (KneserVertices kneserGraph)
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

section Theta

variable {V : Type*} [Fintype V]

/-- `α(H^{⊠r}) ≤ ϑ(H)^r` (Lovász 1979, Lemma 2 and Lemma 3), from the feasible-value form. -/
theorem indepNumber_strongPower_le_theta_pow [Nonempty V] (H : SimpleGraph V) (r : ℕ) :
    (indepNumber (strongPower H r) : ℝ) ≤ lovaszTheta H ^ r := by
  by_contra hlt
  push Not at hlt
  set α : ℝ := (indepNumber (strongPower H r) : ℝ)
  have hev : ∀ᶠ t in 𝓝 (lovaszTheta H), t ^ r < α :=
    ((continuous_pow r).tendsto (lovaszTheta H)).eventually (gt_mem_nhds hlt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hne := lovaszTheta_set_nonempty H
  obtain ⟨t, ht, htlt⟩ := Real.lt_sInf_add_pos hne hδ
  obtain ⟨d, u, c, hu, hc, hval⟩ := ht
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hbdd : BddBelow { t : ℝ | ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthonormalRep H d u ∧ (∑ i : Fin d, (c i) ^ 2 = 1) ∧
      (∀ v : V, (∑ i : Fin d, c i * u v i) ≠ 0 ∧
        1 / (∑ i : Fin d, c i * u v i) ^ 2 ≤ t) } := by
    refine ⟨0, ?_⟩
    rintro s ⟨d', u', c', -, -, hs⟩
    exact (by positivity : (0 : ℝ) ≤ 1 / (∑ i, c' i * u' v₀ i) ^ 2).trans (hs v₀).2
  have hge : lovaszTheta H ≤ t := csInf_le hbdd ⟨d, u, c, hu, hc, hval⟩
  have h1 := hball (y := t) (by
    rw [Real.dist_eq, abs_lt]; unfold lovaszTheta at hge ⊢; constructor <;> linarith)
  have h2 := indepNumber_strongPower_le_of_feasible hu hc hval r
  linarith

end Theta

section Embedding

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem disjoint_piFinset_iff {r m : ℕ} (s t : Fin r → Finset (Fin m)) :
    Disjoint (Fintype.piFinset s) (Fintype.piFinset t) ↔ ∃ j, Disjoint (s j) (t j) := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    choose f hf using fun j => Finset.not_disjoint_iff.1 (hall j)
    exact Finset.disjoint_left.1 h (Fintype.mem_piFinset.2 fun j => (hf j).1)
      (Fintype.mem_piFinset.2 fun j => (hf j).2)
  · rintro ⟨j, hj⟩
    exact Fintype.piFinset_disjoint_of_disjoint s t hj

/-- Adjacency in the co-normal power `(Ḡ^{⊠r})ᶜ`: some coordinate is adjacent in `G`. -/
theorem conormal_adj_iff (G : SimpleGraph W) {r : ℕ} (u v : Fin r → W) :
    (strongPower Gᶜ r)ᶜ.Adj u v ↔ ∃ j, G.Adj (u j) (v j) := by
  rw [SimpleGraph.compl_adj]
  change (u ≠ v ∧ ¬(u ≠ v ∧ ∀ j, u j = v j ∨ Gᶜ.Adj (u j) (v j))) ↔ _
  constructor
  · rintro ⟨hne, hn⟩
    by_contra hall
    push Not at hall
    refine hn ⟨hne, fun j => ?_⟩
    by_cases h : u j = v j
    · exact Or.inl h
    · exact Or.inr ((SimpleGraph.compl_adj _ _ _).2 ⟨h, hall j⟩)
  · rintro ⟨j, hj⟩
    have hne : u ≠ v := fun h => (G.loopless.irrefl (v j)) (by rw [h] at hj; exact hj)
    refine ⟨hne, fun ⟨_, hall⟩ => ?_⟩
    rcases hall j with h | h
    · exact (G.loopless.irrefl (v j)) (by rw [h] at hj; exact hj)
    · exact ((SimpleGraph.compl_adj _ _ _).1 h).2 hj

/-- The Cartesian-product set representation of the co-normal power. -/
noncomputable def conormalEmbedding {G : SimpleGraph W} {n₀ k₀ : ℕ} (hk₀ : 0 < k₀)
    (e : InducedEmbedding G (kneserGraph n₀ k₀)) (r : ℕ) :
    InducedEmbedding (strongPower Gᶜ r)ᶜ (kneserGraph (n₀ ^ r) (k₀ ^ r)) :=
  kneserEmbeddingOfRep (β := Fin r → Fin n₀) (pow_pos hk₀ r) (by simp)
    (fun u => Fintype.piFinset fun j => (e.toFun (u j)).val)
    (fun u => by simp [(e.toFun _).property])
    (by
      intro u v h
      funext j
      have hne : ∀ (w : Fin r → W) b, (e.toFun (w b)).val.Nonempty := fun w b =>
        Finset.card_pos.1 (by rw [(e.toFun (w b)).property]; exact hk₀)
      have := congrArg (fun T => T.image fun f => f j) h
      simp only at this
      rw [Fintype.eval_image_piFinset _ j (fun b _ => hne u b),
        Fintype.eval_image_piFinset _ j (fun b _ => hne v b)] at this
      exact e.inj (Subtype.ext this))
    (by
      intro u v
      rw [conormal_adj_iff, disjoint_piFinset_iff]
      refine exists_congr fun j => ?_
      rw [e.adj_iff, kneser_adj_iff hk₀])

/-- Independent sets of the co-normal power have at most `α(G)^r` elements. -/
theorem card_le_of_conormal_indep {G : SimpleGraph W} {r : ℕ} {S : Finset (Fin r → W)}
    (hS : ((strongPower Gᶜ r)ᶜ)ᶜ.IsClique (S : Set (Fin r → W))) :
    S.card ≤ indepNumber G ^ r := by
  rw [compl_compl] at hS
  have hproj : ∀ j, IsIndepSet G (S.image fun f => f j) := by
    intro j a ha b hb hab
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hb
    by_cases hfg : f = g
    · subst hfg; exact G.loopless.irrefl _ hab
    · have h := (hS hf hg hfg).2 j
      rcases h with h | h
      · rw [h] at hab; exact G.loopless.irrefl _ hab
      · exact ((SimpleGraph.compl_adj _ _ _).1 h).2 hab
  calc S.card ≤ (Fintype.piFinset fun j => S.image fun f => f j).card :=
        Finset.card_le_card fun f hf => Fintype.mem_piFinset.2 fun j =>
          Finset.mem_image_of_mem _ hf
    _ = ∏ j, (S.image fun f => f j).card := Fintype.card_piFinset _
    _ ≤ ∏ _j : Fin r, indepNumber G := Finset.prod_le_prod' fun j _ =>
        card_le_indepNumber (hproj j)
    _ = indepNumber G ^ r := by simp

/-- Cliques of the co-normal power have at most `ϑ(Ḡ)^r` elements. -/
theorem card_le_of_conormal_clique [Nonempty W] {G : SimpleGraph W} {r : ℕ}
    {K : Finset (Fin r → W)} (hK : (strongPower Gᶜ r)ᶜ.IsClique (K : Set (Fin r → W))) :
    (K.card : ℝ) ≤ lovaszTheta Gᶜ ^ r := by
  have hind : IsIndepSet (strongPower Gᶜ r) K := by
    intro a ha b hb hab
    by_cases h : a = b
    · subst h; exact (strongPower Gᶜ r).loopless.irrefl _ hab
    · exact ((SimpleGraph.compl_adj _ _ _).1 (hK ha hb h)).2 hab
  calc (K.card : ℝ) ≤ indepNumber (strongPower Gᶜ r) := by exact_mod_cast card_le_indepNumber hind
    _ ≤ _ := indepNumber_strongPower_le_theta_pow _ r

/-- **Theorem 4 (co-normal power lower bound), imperfection-ratio form.** For any upper
bounds `a ≥ α(G)` and `T ≥ ϑ(Ḡ)`,
`imp(KG(n₀^r, k₀^r)) ≥ imp(G^{*r}) ≥ (|V(G)| / (a T))^r`. -/
theorem conormal_lower_bound [Nonempty W] {G : SimpleGraph W} {n₀ k₀ : ℕ} (hk₀ : 0 < k₀)
    (e : InducedEmbedding G (kneserGraph n₀ k₀)) (r : ℕ) {a T : ℝ}
    (ha : (indepNumber G : ℝ) ≤ a) (hT : lovaszTheta Gᶜ ≤ T) :
    ((Fintype.card W : ℝ) / (a * T)) ^ r ≤ impRatio (strongPower Gᶜ r)ᶜ ∧
      impRatio (strongPower Gᶜ r)ᶜ ≤ impRatio (kneserGraph (n₀ ^ r) (k₀ ^ r)) := by
  refine ⟨?_, impRatio_le_of_embedding (conormalEmbedding hk₀ e r)⟩
  have hα1 : (1 : ℝ) ≤ indepNumber G := by exact_mod_cast one_le_indepNumber G
  have hθ1 : (1 : ℝ) ≤ lovaszTheta Gᶜ :=
    (by exact_mod_cast one_le_indepNumber Gᶜ : (1 : ℝ) ≤ indepNumber Gᶜ).trans
      (indepNumber_le_lovaszTheta Gᶜ)
  have ha0 : 0 < a := by linarith
  have hT0 : 0 < T := by linarith
  have h := card_div_le_impRatio (strongPower Gᶜ r)ᶜ (pow_pos ha0 r) (pow_pos hT0 r)
    (fun K hK => (card_le_of_conormal_clique hK).trans (pow_le_pow_left₀ (by linarith) hT r))
    (fun S hS => by
      have := card_le_of_conormal_indep hS
      calc (S.card : ℝ) ≤ ((indepNumber G ^ r : ℕ) : ℝ) := by exact_mod_cast this
        _ = (indepNumber G : ℝ) ^ r := by push_cast; ring
        _ ≤ a ^ r := pow_le_pow_left₀ (by linarith) ha r)
  refine le_trans (le_of_eq ?_) h
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow, mul_pow]

end Embedding

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
