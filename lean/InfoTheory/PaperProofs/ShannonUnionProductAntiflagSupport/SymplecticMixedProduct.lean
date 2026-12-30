import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.SymplecticGraph
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.GraphFamily

/-! Exact mixed-product independence number and Shannon capacity for binary symplectic graphs
(equation (9) of Section IV): for `m ≥ 2` and all `i, j ≥ 0`,
`α(Σ_mᶜ^{⊠ i} ⊠ Σ_m^{⊠ j}) = Θ(Σ_mᶜ^{⊠ i} ⊠ Σ_m^{⊠ j}) = min(a^i c^j, (n/b)^i b^j)
  = min_{b ≤ τ ≤ c} (n/τ)^i τ^j`. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known

section LovaszThetaMultiplicative

variable {V W : Type*} [Fintype V] [Fintype W]

omit [Fintype V] [Fintype W] in
/-- Tensor product of two orthonormal representations gives a feasible representation of the
strong product with value the product of the two values. -/
theorem lovaszTheta_feasible_strongProd {G : SimpleGraph V} {H : SimpleGraph W}
    {t₁ t₂ : ℝ} {d₁ d₂ : ℕ}
    {u₁ : V → Fin d₁ → ℝ} {c₁ : Fin d₁ → ℝ}
    {u₂ : W → Fin d₂ → ℝ} {c₂ : Fin d₂ → ℝ}
    (hu₁ : IsOrthonormalRep G d₁ u₁) (hc₁ : ∑ i, c₁ i ^ 2 = 1)
    (ht₁ : ∀ v : V, (∑ i, c₁ i * u₁ v i) ≠ 0 ∧ 1 / (∑ i, c₁ i * u₁ v i) ^ 2 ≤ t₁)
    (hu₂ : IsOrthonormalRep H d₂ u₂) (hc₂ : ∑ j, c₂ j ^ 2 = 1)
    (ht₂ : ∀ w : W, (∑ j, c₂ j * u₂ w j) ≠ 0 ∧ 1 / (∑ j, c₂ j * u₂ w j) ^ 2 ≤ t₂) :
    ∃ (U : V × W → Fin (d₁ * d₂) → ℝ) (C : Fin (d₁ * d₂) → ℝ),
      IsOrthonormalRep (strongProd G H) (d₁ * d₂) U ∧ (∑ k, C k ^ 2 = 1) ∧
      (∀ p, (∑ k, C k * U p k) ≠ 0 ∧ 1 / (∑ k, C k * U p k) ^ 2 ≤ t₁ * t₂) := by
  let U : V × W → Fin (d₁ * d₂) → ℝ :=
    fun p k => u₁ p.1 (finProdFinEquiv.symm k).1 * u₂ p.2 (finProdFinEquiv.symm k).2
  let C : Fin (d₁ * d₂) → ℝ :=
    fun k => c₁ (finProdFinEquiv.symm k).1 * c₂ (finProdFinEquiv.symm k).2
  have hsum (f₁ : Fin d₁ → ℝ) (f₂ : Fin d₂ → ℝ) :
      ∑ k : Fin (d₁ * d₂), f₁ (finProdFinEquiv.symm k).1 * f₂ (finProdFinEquiv.symm k).2 =
        (∑ i, f₁ i) * (∑ j, f₂ j) := by
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun q : Fin d₁ × Fin d₂ => f₁ q.1 * f₂ q.2),
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  refine ⟨U, C, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p
    have hmul : ∀ k : Fin (d₁ * d₂), U p k ^ 2 =
        u₁ p.1 (finProdFinEquiv.symm k).1 ^ 2 * u₂ p.2 (finProdFinEquiv.symm k).2 ^ 2 :=
      fun k => mul_pow _ _ 2
    simp_rw [hmul]
    rw [hsum (fun i => u₁ p.1 i ^ 2) (fun j => u₂ p.2 j ^ 2), hu₁.1 p.1, hu₂.1 p.2, one_mul]
  · intro p q hpq hna
    have hmul : ∀ k : Fin (d₁ * d₂), U p k * U q k =
        (u₁ p.1 (finProdFinEquiv.symm k).1 * u₁ q.1 (finProdFinEquiv.symm k).1) *
        (u₂ p.2 (finProdFinEquiv.symm k).2 * u₂ q.2 (finProdFinEquiv.symm k).2) := by
      intro k; dsimp [U]; ring
    simp_rw [hmul]
    rw [hsum (fun i => u₁ p.1 i * u₁ q.1 i) (fun j => u₂ p.2 j * u₂ q.2 j)]
    have hsep : (p.1 ≠ q.1 ∧ ¬ G.Adj p.1 q.1) ∨ (p.2 ≠ q.2 ∧ ¬ H.Adj p.2 q.2) := by
      by_contra hcon
      push Not at hcon
      refine hna ⟨hpq, ?_, ?_⟩
      · by_cases h1 : p.1 = q.1
        · exact Or.inl h1
        · exact Or.inr (hcon.1 h1)
      · by_cases h2 : p.2 = q.2
        · exact Or.inl h2
        · exact Or.inr (hcon.2 h2)
    rcases hsep with ⟨h1, ha1⟩ | ⟨h2, ha2⟩
    · rw [hu₁.2 p.1 q.1 h1 ha1, zero_mul]
    · rw [hu₂.2 p.2 q.2 h2 ha2, mul_zero]
  · have hmul : ∀ k : Fin (d₁ * d₂), C k ^ 2 =
        c₁ (finProdFinEquiv.symm k).1 ^ 2 * c₂ (finProdFinEquiv.symm k).2 ^ 2 :=
      fun k => mul_pow _ _ 2
    simp_rw [hmul]
    rw [hsum (fun i => c₁ i ^ 2) (fun j => c₂ j ^ 2), hc₁, hc₂, one_mul]
  · intro p
    have hmul : ∀ k : Fin (d₁ * d₂), C k * U p k =
        (c₁ (finProdFinEquiv.symm k).1 * u₁ p.1 (finProdFinEquiv.symm k).1) *
        (c₂ (finProdFinEquiv.symm k).2 * u₂ p.2 (finProdFinEquiv.symm k).2) := by
      intro k; dsimp [C, U]; ring
    simp_rw [hmul]
    rw [hsum (fun i => c₁ i * u₁ p.1 i) (fun j => c₂ j * u₂ p.2 j)]
    refine ⟨mul_ne_zero (ht₁ p.1).1 (ht₂ p.2).1, ?_⟩
    rw [mul_pow, one_div, mul_inv]
    simpa only [one_div] using mul_le_mul (ht₁ p.1).2 (ht₂ p.2).2 (by positivity)
      (le_trans (by positivity) (ht₁ p.1).2)

/-- Submultiplicativity of Lovász theta under strong products:
`ϑ(G ⊠ H) ≤ ϑ(G) * ϑ(H)`. -/
theorem lovaszTheta_strongProd_le [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    lovaszTheta (strongProd G H) ≤ lovaszTheta G * lovaszTheta H := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hHpos : 0 < lovaszTheta H := by
    have h1 : (1 : ℝ) ≤ indepNumber H := by exact_mod_cast one_le_indepNumber H
    exact zero_lt_one.trans_le (h1.trans (indepNumber_le_lovaszTheta H))
  have hstep : ∀ t₁ ∈ {t : ℝ | ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthonormalRep G d u ∧ (∑ i, c i ^ 2 = 1) ∧
      ∀ v, (∑ i, c i * u v i) ≠ 0 ∧ 1 / (∑ i, c i * u v i) ^ 2 ≤ t},
      lovaszTheta (strongProd G H) ≤ t₁ * lovaszTheta H := by
    rintro t₁ ⟨d₁, u₁, c₁, hu₁, hc₁, ht₁⟩
    have ht₁pos : 0 < t₁ :=
      lt_of_lt_of_le (by have := (ht₁ v₀).1; positivity) (ht₁ v₀).2
    rw [← div_le_iff₀' ht₁pos]
    refine le_csInf (lovaszTheta_set_nonempty H) ?_
    rintro t₂ ⟨d₂, u₂, c₂, hu₂, hc₂, ht₂⟩
    rw [div_le_iff₀' ht₁pos]
    obtain ⟨U, C, hU, hC, hUC⟩ := lovaszTheta_feasible_strongProd hu₁ hc₁ ht₁ hu₂ hc₂ ht₂
    exact csInf_le (lovaszTheta_set_bddBelow (strongProd G H)) ⟨d₁ * d₂, U, C, hU, hC, hUC⟩
  rw [← div_le_iff₀ hHpos]
  refine le_csInf (lovaszTheta_set_nonempty G) ?_
  intro t₁ ht₁
  rw [div_le_iff₀ hHpos]
  exact hstep t₁ ht₁

/-- Submultiplicativity of Lovász theta under strong powers:
`ϑ(G^{⊠ k}) ≤ ϑ(G)^k`. -/
theorem lovaszTheta_strongPower_le [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    lovaszTheta (strongPower G k) ≤ lovaszTheta G ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero]
    let u : (Fin 0 → V) → Fin 1 → ℝ := fun _ _ => 1
    let c : Fin 1 → ℝ := fun _ => 1
    refine csInf_le (lovaszTheta_set_bddBelow (strongPower G 0)) ⟨1, u, c, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x; simp [u]
    · intro x y hne _; exact (hne (Subsingleton.elim x y)).elim
    · simp [c]
    · intro x; simp [c, u]
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hpos : 0 ≤ lovaszTheta (strongPower G k) :=
      le_trans (Nat.cast_nonneg _) (indepNumber_le_lovaszTheta (strongPower G k))
    have hroot : lovaszTheta (strongPower G k) ^ ((1 : ℝ) / k) ≤ lovaszTheta G := by
      refine le_csInf (lovaszTheta_set_nonempty G) ?_
      rintro t ⟨d, u, c, hu, hc, ht⟩
      have ht0 : 0 ≤ t := le_trans (by positivity) (ht v₀).2
      obtain ⟨U, C, hU, hC, hUC⟩ := lovaszTheta_feasible_strongPower hu hc ht k
      have hle : lovaszTheta (strongPower G k) ≤ t ^ k :=
        csInf_le (lovaszTheta_set_bddBelow (strongPower G k)) ⟨d ^ k, U, C, hU, hC, hUC⟩
      calc lovaszTheta (strongPower G k) ^ ((1 : ℝ) / k)
          ≤ (t ^ k) ^ ((1 : ℝ) / k) := Real.rpow_le_rpow hpos hle (by positivity)
        _ = t := by rw [one_div]; exact Real.pow_rpow_inv_natCast ht0 hk.ne'
    have hpow := pow_le_pow_left₀ (by positivity) hroot k
    rwa [one_div, Real.rpow_inv_natCast_pow hpos hk.ne'] at hpow

end LovaszThetaMultiplicative

section AveragedCliqueCover

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Finite automorphism group of a graph `G`, represented as a subtype of `V ≃ V`
so `Fintype` is automatic. -/
private abbrev GraphAut (G : SimpleGraph V) :=
  { e : V ≃ V // ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y }

private def GraphAut.ofIso {G : SimpleGraph V} (f : G ≃g G) : GraphAut G :=
  ⟨f.toEquiv, fun _ _ => f.map_rel_iff⟩

private def GraphAut.comp {G : SimpleGraph V} (f g : GraphAut G) : GraphAut G :=
  ⟨g.1.trans f.1, fun x y => (f.2 (g.1 x) (g.1 y)).trans (g.2 x y)⟩

private def GraphAut.symm {G : SimpleGraph V} (f : GraphAut G) : GraphAut G :=
  ⟨f.1.symm, fun x y => by
    have h := (f.2 (f.1.symm x) (f.1.symm y)).symm
    simpa only [Equiv.apply_symm_apply] using h⟩

private lemma card_aut_map_eq [DecidableEq V] {G : SimpleGraph V} [Fintype (GraphAut G)]
    (htrans : ∀ u v : V, ∃ f : G ≃g G, f u = v) (u v : V) :
    Fintype.card V * (Finset.univ.filter (fun f : GraphAut G => f.1 u = v)).card =
      Fintype.card (GraphAut G) := by
  have heq : ∀ v₁ v₂ : V,
      (Finset.univ.filter (fun f : GraphAut G => f.1 u = v₁)).card =
      (Finset.univ.filter (fun f : GraphAut G => f.1 u = v₂)).card := by
    intro v₁ v₂
    obtain ⟨g, hg⟩ := htrans v₁ v₂
    let gA : GraphAut G := GraphAut.ofIso g
    refine Finset.card_bij (fun f _ => GraphAut.comp gA f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      change g (f.1 u) = v₂
      rw [hf, hg]
    · intro f₁ _ f₂ _ h
      apply Subtype.ext
      ext x
      have hx := congrFun (congrArg (fun e : GraphAut G => (e.1 : V → V)) h) x
      exact g.injective hx
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨GraphAut.comp (GraphAut.symm gA) f, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change g.symm (f.1 u) = v₁
        rw [hf, ← hg]
        exact g.symm_apply_apply v₁
      · apply Subtype.ext
        ext x
        change g (g.symm (f.1 x)) = f.1 x
        exact g.apply_symm_apply (f.1 x)
  have hsum : ∑ w : V, (Finset.univ.filter (fun f : GraphAut G => f.1 u = w)).card =
      Fintype.card (GraphAut G) := by
    rw [← Finset.card_univ (α := GraphAut G)]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun f : GraphAut G => f.1 u)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  simp_rw [heq _ v] at hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  exact hsum

private lemma card_aut_mem_clique [DecidableEq V] {G : SimpleGraph V} [Fintype (GraphAut G)]
    (htrans : ∀ u v : V, ∃ f : G ≃g G, f u = v) (C : Finset V) (x : V) :
    Fintype.card V * (Finset.univ.filter (fun f : GraphAut G => x ∈ C.image f.1)).card =
      C.card * Fintype.card (GraphAut G) := by
  have hpart : (Finset.univ.filter (fun f : GraphAut G => x ∈ C.image f.1)).card =
      ∑ u ∈ C, (Finset.univ.filter (fun f : GraphAut G => f.1 u = x)).card := by
    have hbi : (Finset.univ.filter (fun f : GraphAut G => x ∈ C.image f.1)) =
        C.biUnion (fun u => Finset.univ.filter (fun f : GraphAut G => f.1 u = x)) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_biUnion]
    rw [hbi, Finset.card_biUnion]
    intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
    exact hne (f.1.injective (hf₁.trans hf₂.symm))
  rw [hpart, Finset.mul_sum]
  simp_rw [card_aut_map_eq htrans _ x]
  rw [Finset.sum_const, smul_eq_mul]

/-- Averaged clique-cover bound: if `G` is vertex-transitive with a clique `C` of size `b > 0`,
and `Θ(H) ≤ B`, then `α(G^{⊠ r} ⊠ H^{⊠ s}) ≤ (|V|/b)^r * B^s`. -/
theorem indep_mixed_power_le_of_clique_transitive [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (htrans : ∀ u v : V, ∃ f : G ≃g G, f u = v)
    (C : Finset V) (hCpos : 0 < C.card)
    (hCclique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)
    {B : ℝ} (hB : shannonCapacity H ≤ B) (r s : ℕ) :
    (indepNumber (strongProd (strongPower G r) (strongPower H s)) : ℝ) ≤
      ((Fintype.card V : ℝ) / (C.card : ℝ)) ^ r * B ^ s := by
  classical
  have hAutPos : 0 < Fintype.card (GraphAut G) := by
    have : Nonempty (GraphAut G) := ⟨⟨Equiv.refl V, fun _ _ => Iff.rfl⟩⟩
    exact Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hCposR : (0 : ℝ) < C.card := Nat.cast_pos.mpr hCpos
  have hAutPosR : (0 : ℝ) < Fintype.card (GraphAut G) := Nat.cast_pos.mpr hAutPos
  have hBnonneg : 0 ≤ B := (shannonCapacity_nonneg H).trans hB
  obtain ⟨X, hX, hXcard⟩ :=
    exists_indepSet_card_eq_indepNumber (strongProd (strongPower G r) (strongPower H s))
  let slice (vecf : Fin r → GraphAut G) :=
    X.filter (fun p => ∀ t : Fin r, p.1 t ∈ C.image (vecf t).1)
  have hslice_le (vecf : Fin r → GraphAut G) :
      ((slice vecf).card : ℝ) ≤ B ^ s := by
    have hnat : (slice vecf).card ≤ indepNumber (strongPower H s) := by
      have hinj : Set.InjOn Prod.snd (slice vecf : Set ((Fin r → V) × (Fin s → W))) := by
        intro p hp q hq heq
        by_contra hne
        simp only [Finset.mem_coe, slice, Finset.mem_filter] at hp hq
        refine hX p hp.1 q hq.1 ⟨hne, ?_, Or.inl heq⟩
        by_cases h1 : p.1 = q.1
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun t => ?_⟩
          by_cases ht : p.1 t = q.1 t
          · exact Or.inl ht
          · obtain ⟨u, hu, hpu⟩ := Finset.mem_image.mp (hp.2 t)
            obtain ⟨v, hv, hqv⟩ := Finset.mem_image.mp (hq.2 t)
            have huv : u ≠ v := fun h => ht (by rw [← hpu, ← hqv, h])
            have hadj : G.Adj ((vecf t).1 u) ((vecf t).1 v) :=
              ((vecf t).2 u v).2 (hCclique u hu v hv huv)
            exact Or.inr (by rwa [hpu, hqv] at hadj)
      have hind : IsIndepSet (strongPower H s) ((slice vecf).image Prod.snd) := by
        intro y₁ hy₁ y₂ hy₂ hadj
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy₁
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy₂
        have hpq : p ≠ q := fun h => hadj.1 (congrArg Prod.snd h)
        simp only [slice, Finset.mem_filter] at hp hq
        refine hX p hp.1 q hq.1 ⟨hpq, ?_, Or.inr hadj⟩
        by_cases h1 : p.1 = q.1
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun t => ?_⟩
          by_cases ht : p.1 t = q.1 t
          · exact Or.inl ht
          · obtain ⟨u, hu, hpu⟩ := Finset.mem_image.mp (hp.2 t)
            obtain ⟨v, hv, hqv⟩ := Finset.mem_image.mp (hq.2 t)
            have huv : u ≠ v := fun h => ht (by rw [← hpu, ← hqv, h])
            have hadjG : G.Adj ((vecf t).1 u) ((vecf t).1 v) :=
              ((vecf t).2 u v).2 (hCclique u hu v hv huv)
            exact Or.inr (by rwa [hpu, hqv] at hadjG)
      rw [← Finset.card_image_of_injOn hinj]
      exact card_le_indepNumber hind
    exact (Nat.cast_le.mpr hnat).trans
      ((indep_power_le_capacity_pow H s).trans (pow_le_pow_left₀ (shannonCapacity_nonneg H) hB s))
  -- Upper bound on sum over all r-tuples of automorphisms
  have hupper : ∑ vecf : Fin r → GraphAut G, ((slice vecf).card : ℝ) ≤
      (Fintype.card (GraphAut G) : ℝ) ^ r * B ^ s := by
    calc ∑ vecf : Fin r → GraphAut G, ((slice vecf).card : ℝ)
        ≤ ∑ _vecf : Fin r → GraphAut G, B ^ s := Finset.sum_le_sum fun vecf _ => hslice_le vecf
      _ = (Fintype.card (Fin r → GraphAut G) : ℝ) * B ^ s := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card (GraphAut G) : ℝ) ^ r * B ^ s := by
          simp
  -- Exact evaluation of the same sum by swapping order of summation
  have hswap : ∑ vecf : Fin r → GraphAut G, ((slice vecf).card : ℝ) =
      (X.card : ℝ) * ((C.card : ℝ) * (Fintype.card (GraphAut G) : ℝ) / (Fintype.card V : ℝ)) ^ r := by
    have h1 : ∀ vecf : Fin r → GraphAut G,
        ((slice vecf).card : ℝ) =
          ∑ p ∈ X, ∏ t : Fin r, (if p.1 t ∈ C.image (vecf t).1 then (1 : ℝ) else 0) := by
      intro vecf
      dsimp only [slice]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : ∀ t : Fin r, p.1 t ∈ C.image (vecf t).1
      · simp [hp]
      · push Not at hp
        obtain ⟨t₀, ht₀⟩ := hp
        rw [ite_eq_right (by push Not; exact ⟨t₀, ht₀⟩)]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner (p : (Fin r → V) × (Fin s → W)) :
        ∑ vecf : Fin r → GraphAut G,
          ∏ t : Fin r, (if p.1 t ∈ C.image (vecf t).1 then (1 : ℝ) else 0) =
        ((C.card : ℝ) * (Fintype.card (GraphAut G) : ℝ) / (Fintype.card V : ℝ)) ^ r := by
      rw [← Fintype.prod_sum (fun t (f : GraphAut G) =>
        if p.1 t ∈ C.image f.1 then (1 : ℝ) else 0)]
      have hfac (t : Fin r) :
          ∑ f : GraphAut G, (if p.1 t ∈ C.image f.1 then (1 : ℝ) else 0) =
            (C.card : ℝ) * (Fintype.card (GraphAut G) : ℝ) / (Fintype.card V : ℝ) := by
        rw [Finset.sum_boole]
        have hnat := card_aut_mem_clique htrans C (p.1 t)
        have hreal : (Fintype.card V : ℝ) *
            ((Finset.univ.filter (fun f : GraphAut G => p.1 t ∈ C.image f.1)).card : ℝ) =
            (C.card : ℝ) * (Fintype.card (GraphAut G) : ℝ) := by
          exact_mod_cast hnat
        exact eq_div_of_mul_eq hVpos.ne' (by linarith)
      simp_rw [hfac]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hinner, Finset.sum_const, nsmul_eq_mul]
  rw [← hXcard]
  rw [hswap] at hupper
  have hfac_pos : 0 < ((C.card : ℝ) * (Fintype.card (GraphAut G) : ℝ) / (Fintype.card V : ℝ)) ^ r :=
    by positivity
  have hle : (X.card : ℝ) ≤
      (Fintype.card (GraphAut G) : ℝ) ^ r * B ^ s /
      ((C.card : ℝ) * (Fintype.card (GraphAut G) : ℝ) / (Fintype.card V : ℝ)) ^ r :=
    (le_div_iff₀ hfac_pos).2 hupper
  refine hle.trans_eq ?_
  rw [div_pow, div_pow, mul_pow]
  field_simp [hVpos.ne', hCposR.ne', hAutPosR.ne']

end AveragedCliqueCover

section MixedProductIsos

variable {V W : Type*} [Fintype V] [Fintype W]

private def strongPower_strongProd_iso (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    strongPower (strongProd G H) k ≃g strongProd (strongPower G k) (strongPower H k) := by
  let e : (Fin k → V × W) ≃ ((Fin k → V) × (Fin k → W)) :=
    ⟨fun x => (fun t => (x t).1, fun t => (x t).2),
      fun y t => (y.1 t, y.2 t), fun _ => rfl, fun _ => rfl⟩
  refine ⟨e, fun {x y} => ?_⟩
  constructor
  · intro h
    refine ⟨fun he => h.1 (e.symm.injective (by simp [he])), fun t => ?_⟩
    by_cases hxt : x t = y t
    · exact Or.inl hxt
    · refine Or.inr ⟨hxt, ?_, ?_⟩
      · rcases h.2.1 with h1 | h1
        · exact Or.inl (congrFun h1 t)
        · exact h1.2 t
      · rcases h.2.2 with h2 | h2
        · exact Or.inl (congrFun h2 t)
        · exact h2.2 t
  · intro h
    refine ⟨fun he => h.1 (e.injective he), ?_, ?_⟩
    · by_cases h1 : (e x).1 = (e y).1
      · exact Or.inl h1
      · refine Or.inr ⟨h1, fun t => ?_⟩
        rcases h.2 t with ht | ht
        · exact Or.inl (congrArg Prod.fst ht)
        · exact ht.2.1
    · by_cases h2 : (e x).2 = (e y).2
      · exact Or.inl h2
      · refine Or.inr ⟨h2, fun t => ?_⟩
        rcases h.2 t with ht | ht
        · exact Or.inl (congrArg Prod.snd ht)
        · exact ht.2.2

def strongPower_mul_iso (G : SimpleGraph V) (a b : ℕ) :
    strongPower (strongPower G a) b ≃g strongPower G (a * b) := by
  let f : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  let e : (Fin b → Fin a → V) ≃ (Fin (a * b) → V) :=
    ⟨fun x t => x (f.symm t).2 (f.symm t).1,
      fun y j i => y (f (i, j)),
      fun x => by ext j i; simp,
      fun y => by ext t; simp⟩
  refine ⟨e, fun {x y} => ?_⟩
  constructor
  · intro h
    refine ⟨fun he => h.1 (e.symm.injective (by simp [he])), fun j => ?_⟩
    by_cases hj : x j = y j
    · exact Or.inl hj
    · refine Or.inr ⟨hj, fun i => ?_⟩
      have ht := h.2 (f (i, j))
      simpa [e] using ht
  · intro h
    refine ⟨fun he => h.1 (e.injective he), fun t => ?_⟩
    rcases h.2 (f.symm t).2 with hj | hj
    · exact Or.inl (by change x _ _ = y _ _; rw [hj])
    · exact hj.2 (f.symm t).1

private def strongPower_add_iso (G : SimpleGraph V) (a b : ℕ) :
    strongPower G (a + b) ≃g strongProd (strongPower G a) (strongPower G b) := by
  let f : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let e : (Fin (a + b) → V) ≃ ((Fin a → V) × (Fin b → V)) :=
    ⟨fun x => (fun i => x (f (Sum.inl i)), fun j => x (f (Sum.inr j))),
      fun y t => Sum.elim y.1 y.2 (f.symm t),
      fun x => by
        ext t
        dsimp only
        cases h : f.symm t with
        | inl a' =>
          have ht : f (Sum.inl a') = t := by rw [← h, Equiv.apply_symm_apply]
          simp [ht]
        | inr b' =>
          have ht : f (Sum.inr b') = t := by rw [← h, Equiv.apply_symm_apply]
          simp [ht],
      fun y => by ext i <;> simp⟩
  refine ⟨e, fun {x y} => ?_⟩
  constructor
  · intro h
    refine ⟨fun he => h.1 (e.symm.injective (by simp [he])), fun t => ?_⟩
    cases ht : f.symm t with
    | inl i =>
      have h1 : x t = (e x).1 i ∧ y t = (e y).1 i := by
        simp [e, ← ht]
      rw [h1.1, h1.2]
      rcases h.2.1 with heq | hadj
      · exact Or.inl (congrFun heq i)
      · exact hadj.2 i
    | inr j =>
      have h2 : x t = (e x).2 j ∧ y t = (e y).2 j := by
        simp [e, ← ht]
      rw [h2.1, h2.2]
      rcases h.2.2 with heq | hadj
      · exact Or.inl (congrFun heq j)
      · exact hadj.2 j
  · intro h
    refine ⟨fun he => h.1 (e.injective he), ?_, ?_⟩
    · by_cases h1 : (e x).1 = (e y).1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, fun i => h.2 (f (Sum.inl i))⟩
    · by_cases h2 : (e x).2 = (e y).2
      · exact Or.inl h2
      · exact Or.inr ⟨h2, fun j => h.2 (f (Sum.inr j))⟩

def strongProd_congr {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    strongProd G₁ H₁ ≃g strongProd G₂ H₂ := by
  refine ⟨Equiv.prodCongr e₁.toEquiv e₂.toEquiv, fun {x y} => ?_⟩
  constructor
  · intro h
    refine ⟨fun he => h.1 (by simp [he]), ?_, ?_⟩
    · exact h.2.1.imp (fun he => e₁.injective he) (fun ha => e₁.map_rel_iff.mp ha)
    · exact h.2.2.imp (fun he => e₂.injective he) (fun ha => e₂.map_rel_iff.mp ha)
  · intro h
    refine ⟨fun he => h.1 (Prod.ext (e₁.injective (congrArg Prod.fst he))
        (e₂.injective (congrArg Prod.snd he))), ?_, ?_⟩
    · exact h.2.1.imp (fun he => congrArg e₁ he) (fun ha => e₁.map_rel_iff.mpr ha)
    · exact h.2.2.imp (fun he => congrArg e₂ he) (fun ha => e₂.map_rel_iff.mpr ha)

private def strongProd_assoc_swap {A B C : Type*}
    (G₁ : SimpleGraph A) (G₂ : SimpleGraph B) (G₃ : SimpleGraph C) :
    strongProd (strongProd G₁ G₂) G₃ ≃g strongProd (strongProd G₁ G₃) G₂ := by
  let e : (A × B) × C ≃ (A × C) × B :=
    ⟨fun x => ((x.1.1, x.2), x.1.2), fun y => ((y.1.1, y.2), y.1.2),
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨e, fun {x y} => ?_⟩
  have hiff (p q : (A × B) × C) :
      (strongProd (strongProd G₁ G₃) G₂).Adj (e p) (e q) ↔
        (strongProd (strongProd G₁ G₂) G₃).Adj p q := by
    constructor
    · intro h
      have hne : p ≠ q := fun he => h.1 (by simp [he])
      refine ⟨hne, ?_, ?_⟩
      · by_cases h12 : p.1 = q.1
        · exact Or.inl h12
        · refine Or.inr ⟨h12, ?_, h.2.2⟩
          rcases h.2.1 with h13 | h13
          · exact Or.inl (congrArg (Prod.fst : A × C → A) h13)
          · exact h13.2.1
      · rcases h.2.1 with h13 | h13
        · exact Or.inl (congrArg (Prod.snd : A × C → C) h13)
        · exact h13.2.2
    · intro h
      have hne : e p ≠ e q := fun he => h.1 (e.injective he)
      refine ⟨hne, ?_, ?_⟩
      · by_cases h13 : (e p).1 = (e q).1
        · exact Or.inl h13
        · refine Or.inr ⟨h13, ?_, h.2.2⟩
          rcases h.2.1 with h12 | h12
          · exact Or.inl (congrArg Prod.fst h12 : p.1.1 = q.1.1)
          · exact h12.2.1
      · rcases h.2.1 with h12 | h12
        · exact Or.inl (congrArg Prod.snd h12 : p.1.2 = q.1.2)
        · exact h12.2.2
  exact hiff x y

private def strongProd_comm_iso {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B) :
    strongProd G H ≃g strongProd H G := by
  refine ⟨Equiv.prodComm A B, fun {x y} => ?_⟩
  constructor
  · intro h
    exact ⟨fun he => h.1 (by simp [he]), h.2.2, h.2.1⟩
  · intro h
    exact ⟨fun he => h.1 (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)), h.2.2, h.2.1⟩

private lemma indepNumber_strongPower_ge_pow [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    indepNumber G ^ k ≤ indepNumber (strongPower G k) := by
  induction k with
  | zero => simp [indepNumber_strongPower_zero]
  | succ k ih =>
    rw [pow_succ]
    have h1 : indepNumber G ^ k * indepNumber G ≤
        indepNumber (strongPower G k) * indepNumber (strongPower G 1) := by
      have hpow1 : indepNumber (strongPower G 1) = indepNumber G := by
        let e : strongPower G 1 ≃g G :=
          ⟨Equiv.funUnique (Fin 1) V, fun {x y} => by
            change G.Adj (x 0) (y 0) ↔ _
            constructor
            · exact fun h => ⟨fun he => h.ne (congrFun he 0),
                fun i => by simpa only [Fin.fin_one_eq_zero i] using Or.inr h⟩
            · intro h
              exact (h.2 0).resolve_left (fun he => h.1 (funext fun i => by
                simpa only [Fin.fin_one_eq_zero i] using he))⟩
        exact family_indep_relabel e
      rw [hpow1]
      exact Nat.mul_le_mul_right _ ih
    exact h1.trans (indepNumber_strongPower_add_ge G k 1)

private def strongPower_cast_iso {A : Type*} (G : SimpleGraph A) {a b : ℕ} (h : a = b) :
    strongPower G a ≃g strongPower G b :=
  h ▸ SimpleGraph.Iso.refl

private lemma indep_mixed_ge_left [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) {i j : ℕ} (hij : j ≤ i) :
    indepNumber (strongProd G H) ^ j * indepNumber G ^ (i - j) ≤
      indepNumber (strongProd (strongPower G i) (strongPower H j)) := by
  have hiso : strongProd (strongPower G i) (strongPower H j) ≃g
      strongProd (strongPower (strongProd G H) j) (strongPower G (i - j)) := by
    have h1 : strongPower G i ≃g strongProd (strongPower G j) (strongPower G (i - j)) :=
      (strongPower_cast_iso G (Nat.add_sub_of_le hij).symm).trans (strongPower_add_iso G j (i - j))
    exact (strongProd_congr h1 SimpleGraph.Iso.refl).trans <|
      (strongProd_assoc_swap _ _ _).trans <|
      strongProd_congr (strongPower_strongProd_iso G H j).symm SimpleGraph.Iso.refl
  rw [family_indep_relabel hiso]
  exact (Nat.mul_le_mul (indepNumber_strongPower_ge_pow _ j)
    (indepNumber_strongPower_ge_pow _ (i - j))).trans (strongProd_indep_ge _ _)

private lemma indep_mixed_ge_right [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) {i j : ℕ} (hji : i ≤ j) :
    indepNumber (strongProd G H) ^ i * indepNumber H ^ (j - i) ≤
      indepNumber (strongProd (strongPower G i) (strongPower H j)) := by
  have hiso : strongProd (strongPower G i) (strongPower H j) ≃g
      strongProd (strongPower (strongProd G H) i) (strongPower H (j - i)) := by
    have h1 : strongPower H j ≃g strongProd (strongPower H i) (strongPower H (j - i)) :=
      (strongPower_cast_iso H (Nat.add_sub_of_le hji).symm).trans (strongPower_add_iso H i (j - i))
    exact (strongProd_congr SimpleGraph.Iso.refl h1).trans <|
      (strongProd_comm_iso _ _).trans <|
      (strongProd_assoc_swap _ _ _).trans <|
      strongProd_congr ((strongProd_comm_iso _ _).trans (strongPower_strongProd_iso G H i).symm)
        SimpleGraph.Iso.refl
  rw [family_indep_relabel hiso]
  exact (Nat.mul_le_mul (indepNumber_strongPower_ge_pow _ i)
    (indepNumber_strongPower_ge_pow _ (j - i))).trans (strongProd_indep_ge _ _)

private theorem capacity_mixed_le_of_clique_transitive [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (htrans : ∀ u v : V, ∃ f : G ≃g G, f u = v)
    (C : Finset V) (hCpos : 0 < C.card)
    (hCclique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)
    {B : ℝ} (hB : shannonCapacity H ≤ B) (i j : ℕ) :
    shannonCapacity (strongProd (strongPower G i) (strongPower H j)) ≤
      ((Fintype.card V : ℝ) / (C.card : ℝ)) ^ i * B ^ j := by
  have hB0 : 0 ≤ B := (shannonCapacity_nonneg H).trans hB
  apply capacity_le_of_power_bound _ (by positivity)
  intro k _
  have hiso : strongPower (strongProd (strongPower G i) (strongPower H j)) k ≃g
      strongProd (strongPower G (i * k)) (strongPower H (j * k)) :=
    (strongPower_strongProd_iso _ _ k).trans
      (strongProd_congr (strongPower_mul_iso G i k) (strongPower_mul_iso H j k))
  rw [family_indep_relabel hiso]
  have hbd := indep_mixed_power_le_of_clique_transitive htrans C hCpos hCclique hB (i * k) (j * k)
  refine hbd.trans_eq ?_
  rw [pow_mul, pow_mul, ← mul_pow]

end MixedProductIsos

/-- Exact mixed products for binary symplectic graphs (equation (9)):
for all `m ≥ 2` and integers `i, j ≥ 0`,
`α(Σ_mᶜ^{⊠ i} ⊠ Σ_m^{⊠ j}) = Θ(Σ_mᶜ^{⊠ i} ⊠ Σ_m^{⊠ j}) = min(a^i c^j, (n/b)^i b^j)`. -/
theorem symplectic_mixed_product_exact {m : ℕ} (hm : 2 ≤ m) (i j : ℕ) :
    (indepNumber (strongProd (strongPower (symplecticGraph m)ᶜ i)
        (strongPower (symplecticGraph m) j)) : ℝ) =
      min ((sympA m : ℝ) ^ i * (sympC m : ℝ) ^ j)
          (((sympN m : ℝ) / (sympB m : ℝ)) ^ i * (sympB m : ℝ) ^ j) ∧
    shannonCapacity (strongProd (strongPower (symplecticGraph m)ᶜ i)
        (strongPower (symplecticGraph m) j)) =
      min ((sympA m : ℝ) ^ i * (sympC m : ℝ) ^ j)
          (((sympN m : ℝ) / (sympB m : ℝ)) ^ i * (sympB m : ℝ) ^ j) := by
  have hm1 : 1 ≤ m := by omega
  have : Nonempty (SymplecticVert m) := symplecticVert_nonempty hm1
  let G := (symplecticGraph m)ᶜ
  let H := symplecticGraph m
  let P := strongProd (strongPower G i) (strongPower H j)
  let M : ℝ := min ((sympA m : ℝ) ^ i * (sympC m : ℝ) ^ j)
      (((sympN m : ℝ) / (sympB m : ℝ)) ^ i * (sympB m : ℝ) ^ j)
  have hbpos : (0 : ℝ) < sympB m := by dsimp [sympB]; positivity
  have hn_eq : (sympN m : ℝ) = (sympA m : ℝ) * (sympC m : ℝ) := by
    exact_mod_cast (sympA_mul_sympC m).symm
  -- 1. Lower bound: M ≤ α(P)
  have hlower : M ≤ (indepNumber P : ℝ) := by
    by_cases hij : j ≤ i
    · have hnat : sympN m ^ j * sympA m ^ (i - j) ≤ indepNumber P :=
        (Nat.mul_le_mul (Nat.pow_le_pow_left (symplectic_prod_indep_ge_n m) j)
          (Nat.pow_le_pow_left (symplectic_compl_indep_ge_a m) (i - j))).trans
          (indep_mixed_ge_left G H hij)
      have hreal : (sympA m : ℝ) ^ i * (sympC m : ℝ) ^ j ≤ (indepNumber P : ℝ) := by
        have hcast : (sympN m : ℝ) ^ j * (sympA m : ℝ) ^ (i - j) ≤ (indepNumber P : ℝ) := by
          exact_mod_cast hnat
        refine le_trans ?_ hcast
        rw [hn_eq, mul_pow, mul_assoc, mul_comm ((sympC m : ℝ) ^ j), ← mul_assoc, ← pow_add,
          Nat.add_sub_of_le hij]
      exact (min_le_left _ _).trans hreal
    · have hji : i ≤ j := by omega
      have hnat : sympN m ^ i * sympB m ^ (j - i) ≤ indepNumber P :=
        (Nat.mul_le_mul (Nat.pow_le_pow_left (symplectic_prod_indep_ge_n m) i)
          (Nat.pow_le_pow_left (symplectic_indep_ge_b hm1) (j - i))).trans
          (indep_mixed_ge_right G H hji)
      have hreal : ((sympN m : ℝ) / (sympB m : ℝ)) ^ i * (sympB m : ℝ) ^ j ≤ (indepNumber P : ℝ) := by
        have hcast : (sympN m : ℝ) ^ i * (sympB m : ℝ) ^ (j - i) ≤ (indepNumber P : ℝ) := by
          exact_mod_cast hnat
        refine le_trans ?_ hcast
        rw [div_pow, show (sympB m : ℝ) ^ j = (sympB m : ℝ) ^ i * (sympB m : ℝ) ^ (j - i) by
          rw [← pow_add, Nat.add_sub_of_le hji]]
        field_simp [hbpos.ne']
        rfl
      exact (min_le_right _ _).trans hreal
  -- 2. Upper bound 1: Θ(P) ≤ a^i * c^j via Lovász theta multiplicativity
  have hupper1 : shannonCapacity P ≤ (sympA m : ℝ) ^ i * (sympC m : ℝ) ^ j := by
    calc shannonCapacity P
        ≤ lovaszTheta P := shannonCapacity_le_lovaszTheta P
      _ ≤ lovaszTheta (strongPower G i) * lovaszTheta (strongPower H j) :=
          lovaszTheta_strongProd_le _ _
      _ ≤ lovaszTheta G ^ i * lovaszTheta H ^ j := by
          have hG0 : 0 ≤ lovaszTheta G :=
            le_trans (Nat.cast_nonneg _) (indepNumber_le_lovaszTheta G)
          have hH0 : 0 ≤ lovaszTheta H :=
            le_trans (Nat.cast_nonneg _) (indepNumber_le_lovaszTheta H)
          have hHp0 : 0 ≤ lovaszTheta (strongPower H j) :=
            le_trans (Nat.cast_nonneg _) (indepNumber_le_lovaszTheta _)
          exact mul_le_mul (lovaszTheta_strongPower_le G i) (lovaszTheta_strongPower_le H j)
            hHp0 (pow_nonneg hG0 i)
      _ ≤ (sympA m : ℝ) ^ i * (sympC m : ℝ) ^ j := by
          have hG0 : 0 ≤ lovaszTheta G :=
            le_trans (Nat.cast_nonneg _) (indepNumber_le_lovaszTheta G)
          have hH0 : 0 ≤ lovaszTheta H :=
            le_trans (Nat.cast_nonneg _) (indepNumber_le_lovaszTheta H)
          exact mul_le_mul (pow_le_pow_left₀ hG0 (symplectic_compl_theta_le hm1) i)
            (pow_le_pow_left₀ hH0 (symplectic_theta_le hm1) j)
            (pow_nonneg hH0 j) (pow_nonneg (Nat.cast_nonneg _) i)
  -- 3. Upper bound 2: Θ(P) ≤ (n/b)^i * b^j via averaged clique cover
  have hupper2 : shannonCapacity P ≤ ((sympN m : ℝ) / (sympB m : ℝ)) ^ i * (sympB m : ℝ) ^ j := by
    obtain ⟨C, hCcard, hCcl⟩ := symplectic_compl_clique hm1
    have hCpos : 0 < C.card := by rw [hCcard]; dsimp [sympB]; omega
    have hbd := capacity_mixed_le_of_clique_transitive
      (symplectic_compl_vertex_transitive hm1) C hCpos hCcl
      (symplectic_capacity_le_b m) i j
    rwa [card_symplecticVert, hCcard] at hbd
  -- 4. Combine: M ≤ α(P) ≤ Θ(P) ≤ M
  have hupper : shannonCapacity P ≤ M := le_min hupper1 hupper2
  have hαleΘ : (indepNumber P : ℝ) ≤ shannonCapacity P := le_shannonCapacity P
  exact ⟨le_antisymm (hαleΘ.trans hupper) hlower,
    le_antisymm hupper (hlower.trans hαleΘ)⟩

/-- Monotonicity characterization of the minimum in equation (9):
for all `m ≥ 2` and `i, j ≥ 0`,
`min(a^i c^j, (n/b)^i b^j) = sInf ((fun τ => (n/τ)^i * τ^j) '' [b, c])`,
and every `τ ∈ [b, c]` satisfies `min(...) ≤ (n/τ)^i * τ^j`. -/
theorem symplectic_mixed_min_le_of_mem {m : ℕ} (hm : 2 ≤ m) (i j : ℕ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (sympB m : ℝ) (sympC m : ℝ)) :
    min ((sympA m : ℝ) ^ i * (sympC m : ℝ) ^ j)
        (((sympN m : ℝ) / (sympB m : ℝ)) ^ i * (sympB m : ℝ) ^ j) ≤
      ((sympN m : ℝ) / τ) ^ i * τ ^ j := by
  have hbpos : (0 : ℝ) < sympB m := by dsimp [sympB]; positivity
  have hτpos : 0 < τ := hbpos.trans_le hτ.1
  have hcpos : (0 : ℝ) < sympC m := by dsimp [sympC]; positivity
  have hn_eq : (sympN m : ℝ) = (sympA m : ℝ) * (sympC m : ℝ) := by
    exact_mod_cast (sympA_mul_sympC m).symm
  by_cases hij : j ≤ i
  · refine (min_le_left _ _).trans ?_
    have h1 : ((sympN m : ℝ) / τ) ^ i * τ ^ j = (sympN m : ℝ) ^ i / τ ^ (i - j) := by
      rw [div_pow, show τ ^ i = τ ^ j * τ ^ (i - j) by rw [← pow_add, Nat.add_sub_of_le hij]]
      field_simp [hτpos.ne']
    have h2 : (sympA m : ℝ) ^ i * (sympC m : ℝ) ^ j = (sympN m : ℝ) ^ i / (sympC m : ℝ) ^ (i - j) := by
      rw [hn_eq, mul_pow, show (sympC m : ℝ) ^ i = (sympC m : ℝ) ^ j * (sympC m : ℝ) ^ (i - j) by
        rw [← pow_add, Nat.add_sub_of_le hij]]
      field_simp [hcpos.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hτpos _)
      (pow_le_pow_left₀ hτpos.le hτ.2 _)
  · have hji : i ≤ j := by omega
    refine (min_le_right _ _).trans ?_
    have h1 : ((sympN m : ℝ) / τ) ^ i * τ ^ j = (sympN m : ℝ) ^ i * τ ^ (j - i) := by
      rw [div_pow, show τ ^ j = τ ^ i * τ ^ (j - i) by rw [← pow_add, Nat.add_sub_of_le hji]]
      field_simp [hτpos.ne']
    have h2 : ((sympN m : ℝ) / (sympB m : ℝ)) ^ i * (sympB m : ℝ) ^ j =
        (sympN m : ℝ) ^ i * (sympB m : ℝ) ^ (j - i) := by
      rw [div_pow, show (sympB m : ℝ) ^ j = (sympB m : ℝ) ^ i * (sympB m : ℝ) ^ (j - i) by
        rw [← pow_add, Nat.add_sub_of_le hji]]
      field_simp [hbpos.ne']
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbpos.le hτ.1 _) (by positivity)

theorem symplectic_mixed_min_eq_sInf {m : ℕ} (hm : 2 ≤ m) (i j : ℕ) :
    min ((sympA m : ℝ) ^ i * (sympC m : ℝ) ^ j)
        (((sympN m : ℝ) / (sympB m : ℝ)) ^ i * (sympB m : ℝ) ^ j) =
      sInf ((fun τ : ℝ => ((sympN m : ℝ) / τ) ^ i * τ ^ j) ''
        Set.Icc (sympB m : ℝ) (sympC m : ℝ)) := by
  have hbc : (sympB m : ℝ) ≤ (sympC m : ℝ) := Nat.cast_le.mpr (sympB_le_sympC hm)
  have hcpos : (0 : ℝ) < sympC m := by dsimp [sympC]; positivity
  have hn_eq : (sympN m : ℝ) = (sympA m : ℝ) * (sympC m : ℝ) := by
    exact_mod_cast (sympA_mul_sympC m).symm
  have hne : ((fun τ : ℝ => ((sympN m : ℝ) / τ) ^ i * τ ^ j) ''
      Set.Icc (sympB m : ℝ) (sympC m : ℝ)).Nonempty :=
    ⟨_, (sympB m : ℝ), ⟨le_rfl, hbc⟩, rfl⟩
  have hbdd : BddBelow ((fun τ : ℝ => ((sympN m : ℝ) / τ) ^ i * τ ^ j) ''
      Set.Icc (sympB m : ℝ) (sympC m : ℝ)) :=
    ⟨_, by rintro _ ⟨τ, hτ, rfl⟩; exact symplectic_mixed_min_le_of_mem hm i j hτ⟩
  refine le_antisymm (le_csInf hne ?_) ?_
  · rintro _ ⟨τ, hτ, rfl⟩
    exact symplectic_mixed_min_le_of_mem hm i j hτ
  · refine le_min ?_ ?_
    · have hval : ((sympN m : ℝ) / (sympC m : ℝ)) ^ i * (sympC m : ℝ) ^ j =
          (sympA m : ℝ) ^ i * (sympC m : ℝ) ^ j := by
        rw [hn_eq, mul_div_cancel_right₀ _ hcpos.ne']
      rw [← hval]
      exact csInf_le hbdd ⟨sympC m, ⟨hbc, le_rfl⟩, rfl⟩
    · exact csInf_le hbdd ⟨sympB m, ⟨le_rfl, hbc⟩, rfl⟩

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
