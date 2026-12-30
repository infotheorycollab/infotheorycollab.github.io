import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.IidModel
import Mathlib.Logic.Equiv.Fintype

/-! An i.i.d. labeling contains, up to an event of small probability, a uniformly embedded copy of
an exactly balanced labeling of a smaller vertex set. Hence its mutual information dominates that
of the balanced model. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n N q d : ℕ}

theorem classSize_perm_comp (τ : Fin N → Fin q) (χ : Equiv.Perm (Fin q)) (r : Fin q) :
    classSize (χ ∘ τ) (χ r) = classSize τ r := by
  unfold classSize
  congr 1
  ext v
  simp

theorem balanced_perm_comp {τ : Fin N → Fin q} (h : Balanced τ) (χ : Equiv.Perm (Fin q)) :
    Balanced (χ ∘ τ) := fun r r' => by
  have h1 := classSize_perm_comp τ χ (χ.symm r)
  have h2 := classSize_perm_comp τ χ (χ.symm r')
  rw [Equiv.apply_symm_apply] at h1 h2
  rw [h1, h2]
  exact h _ _

theorem balanced_comp_perm {τ : Fin N → Fin q} (h : Balanced τ) (g : Equiv.Perm (Fin N)) :
    Balanced (τ ∘ g) := fun r r' => by
  rw [classSize_comp, classSize_comp]; exact h r r'

/-- Class sizes of a balanced labeling are `N / q` or `N / q + 1`, and `N % q` of them are the
larger value. -/
theorem balanced_sizes (hq : 0 < q) {τ : Fin N → Fin q} (h : Balanced τ) :
    (∀ r, classSize τ r = N / q ∨ classSize τ r = N / q + 1) ∧
      (univ.filter fun r => classSize τ r = N / q + 1).card = N % q := by
  have hs := sum_classSize τ
  have hdm := Nat.div_add_mod N q
  have hmod := Nat.mod_lt N hq
  have hcard : ∑ _r : Fin q, N / q = q * (N / q) := by simp
  have hcard' : ∑ _r : Fin q, (N / q + 1) = q * (N / q) + q := by simp [mul_add]
  have hlo : ∀ r, N / q ≤ classSize τ r := by
    intro r
    by_contra hc
    push Not at hc
    have h1 : ∀ r', classSize τ r' ≤ N / q := fun r' => (h r' r).trans hc
    have : ∑ r', classSize τ r' < ∑ _r : Fin q, N / q :=
      Finset.sum_lt_sum (fun r' _ => h1 r') ⟨r, mem_univ _, hc⟩
    omega
  have hhi : ∀ r, classSize τ r ≤ N / q + 1 := by
    intro r
    by_contra hc
    push Not at hc
    have h1 : ∀ r', N / q + 1 ≤ classSize τ r' := fun r' => by have := h r r'; omega
    have : ∑ _r : Fin q, (N / q + 1) ≤ ∑ r', classSize τ r' := Finset.sum_le_sum fun r' _ => h1 r'
    omega
  have hor : ∀ r, classSize τ r = N / q ∨ classSize τ r = N / q + 1 := fun r => by
    have := hlo r; have := hhi r; omega
  refine ⟨hor, ?_⟩
  have h2 : ∑ r, classSize τ r = ∑ r, (N / q + if classSize τ r = N / q + 1 then 1 else 0) :=
    Finset.sum_congr rfl fun r _ => by
      rcases hor r with h | h
      · rw [h, if_neg (by omega)]; rfl
      · rw [h, if_pos rfl]
  rw [Finset.sum_add_distrib, hcard, Finset.sum_boole, hs] at h2
  simp only [Nat.cast_id] at h2
  omega

/-- Balanced labelings form one orbit under permutations of vertices and of colors. -/
theorem balanced_orbit (hq : 0 < q) {τ τ' : Fin N → Fin q} (h : Balanced τ) (h' : Balanced τ') :
    ∃ (g : Equiv.Perm (Fin N)) (χ : Equiv.Perm (Fin q)), τ' = χ ∘ τ ∘ g := by
  obtain ⟨h1, h2⟩ := balanced_sizes hq h
  obtain ⟨h1', h2'⟩ := balanced_sizes hq h'
  let p : Fin q → Prop := fun r => classSize τ r = N / q + 1
  let p' : Fin q → Prop := fun r => classSize τ' r = N / q + 1
  have hc : Fintype.card {r // p r} = Fintype.card {r // p' r} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact h2.trans h2'.symm
  let χ : Equiv.Perm (Fin q) := (Fintype.equivOfCardEq hc).extendSubtype
  have hχ (r : Fin q) : classSize (χ ∘ τ) (χ r) = classSize τ' (χ r) := by
    rw [classSize_perm_comp]
    by_cases hr : p r
    · have : p' (χ r) := (Fintype.equivOfCardEq hc).extendSubtype_mem r hr
      exact (show classSize τ r = _ from hr).trans (show classSize τ' (χ r) = _ from this).symm
    · have h3 : ¬ p' (χ r) := (Fintype.equivOfCardEq hc).extendSubtype_not_mem r hr
      rw [(h1 r).resolve_right hr, (h1' (χ r)).resolve_right h3]
  have hχ' (r : Fin q) : classSize (χ ∘ τ) r = classSize τ' r := by
    simpa using hχ (χ.symm r)
  have hfib (r : Fin q) : Nonempty ({v // τ' v = r} ≃ {v // (χ ∘ τ) v = r}) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (hχ' r).symm
  refine ⟨Equiv.ofFiberEquiv fun r => (hfib r).some, χ, ?_⟩
  funext v
  exact (Equiv.ofFiberEquiv_map (fun r => (hfib r).some) v).symm

/-- Number of embeddings that see a balanced labeling. -/
noncomputable def balancedCopies (N : ℕ) (σ : Fin n → Fin q) : ℕ :=
  (univ.filter fun f : Fin N ↪ Fin n => Balanced (σ ∘ f)).card

theorem balancedCopies_symm (N : ℕ) (σ : Fin n → Fin q) (g : Equiv.Perm (Fin n))
    (χ : Equiv.Perm (Fin q)) : balancedCopies N (χ ∘ σ ∘ g) = balancedCopies N σ := by
  unfold balancedCopies
  refine Finset.card_equiv (Equiv.embeddingCongr (Equiv.refl _) g) fun f => ?_
  simp only [Finset.mem_filter, mem_univ, true_and]
  have e : (σ ∘ (Equiv.embeddingCongr (Equiv.refl _) g f)) = σ ∘ g ∘ f := by
    funext v; simp [Equiv.embeddingCongr]
  rw [e]
  constructor
  · intro h
    have h2 := balanced_perm_comp h χ.symm
    convert h2 using 1
    funext v; simp
  · intro h
    exact balanced_perm_comp h χ

/-- Total weight of the labelings that restrict to `τ` on the copy `f`. -/
noncomputable def copyWeight (f : Fin N ↪ Fin n) (τ : Fin N → Fin q) : ℝ :=
  ∑ σ : Fin n → Fin q with σ ∘ f = τ, (balancedCopies N σ : ℝ)⁻¹

theorem copyWeight_const (hq : 0 < q) (f : Fin N ↪ Fin n) {τ τ' : Fin N → Fin q}
    (h : Balanced τ) (h' : Balanced τ') : copyWeight f τ' = copyWeight f τ := by
  obtain ⟨g, χ, rfl⟩ := balanced_orbit hq h h'
  let G : Equiv.Perm (Fin n) := g.viaFintypeEmbedding f
  have hG (v : Fin N) : G (f v) = f (g v) := Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
  unfold copyWeight
  symm
  refine Finset.sum_equiv (Equiv.arrowCongr G.symm χ) (fun σ => ?_) fun σ _ => ?_
  · have e : (Equiv.arrowCongr G.symm χ) σ = χ ∘ σ ∘ G := by
      funext v; simp [Equiv.arrowCongr]
    rw [e, Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · intro hσ
      funext v
      simp only [Function.comp_apply, hG]
      rw [← hσ]; rfl
    · intro hσ
      funext v
      have := congrFun hσ (g.symm v)
      simp only [Function.comp_apply, hG, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq] at this
      exact this
  · have e : (Equiv.arrowCongr G.symm χ) σ = χ ∘ σ ∘ G := by
      funext v; simp [Equiv.arrowCongr]
    rw [e, balancedCopies_symm]

/-- If every class of `σ` has more than `N / q` vertices, a balanced copy exists. -/
theorem balancedCopies_pos (hq : 0 < q) {σ : Fin n → Fin q}
    (h : ∀ r, N / q + 1 ≤ classSize σ r) : 0 < balancedCopies N σ := by
  obtain ⟨τ, hτ⟩ := balancedLabelings_nonempty hq N
  have hτ' : Balanced τ := by simpa [balancedLabelings] using hτ
  have hsz := (balanced_sizes hq hτ').1
  have he (r : Fin q) : Nonempty ({v // τ v = r} ↪ {v // σ v = r}) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_subtype, Fintype.card_subtype]
    change classSize τ r ≤ classSize σ r
    have := h r
    rcases hsz r with h | h <;> omega
  let e := fun r => (he r).some
  have hinj : Function.Injective fun v => ((e (τ v) ⟨v, rfl⟩).1 : Fin n) := by
    intro v w hvw
    have h1 : τ v = τ w := by
      have a := (e (τ v) ⟨v, rfl⟩).2
      have b := (e (τ w) ⟨w, rfl⟩).2
      simp only at hvw
      rw [← a, ← b, hvw]
    have key : ∀ r s (hv : τ v = r) (hw : τ w = s), r = s →
        ((e r ⟨v, hv⟩).1 : Fin n) = (e s ⟨w, hw⟩).1 → v = w := by
      rintro r s hv hw rfl h2
      have := (e r).injective (Subtype.ext h2)
      exact congrArg Subtype.val this
    exact key _ _ rfl rfl h1 hvw
  refine Finset.card_pos.mpr ⟨⟨_, hinj⟩, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨mem_univ _, ?_⟩
  have : (σ ∘ fun v => ((e (τ v) ⟨v, rfl⟩).1 : Fin n)) = τ := by
    funext v; exact (e (τ v) ⟨v, rfl⟩).2
  change Balanced (σ ∘ fun v => ((e (τ v) ⟨v, rfl⟩).1 : Fin n))
  rw [this]; exact hτ'

/-- Probability that an i.i.d. labeling contains no balanced copy. -/
noncomputable def noCopyProb (n N q : ℕ) : ℝ :=
  ((univ.filter fun σ : Fin n → Fin q => balancedCopies N σ = 0).card : ℝ) / (q : ℝ) ^ n

/-- **Comparison.** `P(a balanced copy exists) * I_balanced(N) ≤ I_iid(n)`. -/
theorem sbmInfo_balanced_le_iid (hq : 0 < q) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - noCopyProb n N q) * sbmInfo d (balancedPrior N q) x y ≤ sbmInfo d (iidPrior n q) x y := by
  classical
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  -- unnormalized laws of the labels together with the embedded copy
  let m : (Fin N ↪ Fin n) → (Fin n → Fin q) → ℝ := fun f σ =>
    if Balanced (σ ∘ f) then ((q : ℝ) ^ n)⁻¹ * (balancedCopies N σ : ℝ)⁻¹ else 0
  let bad : (Fin n → Fin q) → ℝ := fun σ => if balancedCopies N σ = 0 then ((q : ℝ) ^ n)⁻¹ else 0
  have hm0 : ∀ f σ, 0 ≤ m f σ := fun f σ => by dsimp only [m]; split_ifs <;> positivity
  have hb0 : ∀ σ, 0 ≤ bad σ := fun σ => by dsimp only [bad]; split_ifs <;> positivity
  have hsplit (σ : Fin n → Fin q) : ∑ f, m f σ + bad σ = iidPrior n q σ := by
    dsimp only [m, bad, iidPrior]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (balancedCopies N σ : ℝ) * _ + _ = _
    split_ifs with h
    · simp [h]
    · have : (balancedCopies N σ : ℝ) ≠ 0 := by exact_mod_cast h
      field_simp
      ring
  let w : Option (Fin N ↪ Fin n) → ℝ := fun o => o.elim (∑ σ, bad σ) fun f => ∑ σ, m f σ
  let v : Option (Fin N ↪ Fin n) → (Fin n → Fin q) → ℝ := fun o σ =>
    o.elim (bad σ / ∑ σ, bad σ) fun f => m f σ / ∑ σ, m f σ
  have hw0 : ∀ o, 0 ≤ w o := by
    rintro (_ | f)
    · exact Finset.sum_nonneg fun σ _ => hb0 σ
    · exact Finset.sum_nonneg fun σ _ => hm0 f σ
  have hv0 : ∀ o σ, 0 ≤ v o σ := by
    rintro (_ | f) σ
    · exact div_nonneg (hb0 σ) (Finset.sum_nonneg fun σ _ => hb0 σ)
    · exact div_nonneg (hm0 f σ) (Finset.sum_nonneg fun σ _ => hm0 f σ)
  have hcancel {F : (Fin n → Fin q) → ℝ} (hF : ∀ σ, 0 ≤ F σ) (σ : Fin n → Fin q) :
      (∑ σ, F σ) * (F σ / ∑ σ, F σ) = F σ := by
    rcases eq_or_ne (∑ σ, F σ) 0 with h | h
    · rw [h, zero_mul, (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => hF σ).mp h σ (mem_univ _)]
    · field_simp
  have hmix : (fun σ => ∑ o, w o * v o σ) = iidPrior n q := by
    funext σ
    rw [Fintype.sum_option, ← hsplit σ, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun f _ => hcancel (hm0 f) σ
    · exact hcancel hb0 σ
  have hw1 : ∑ o, w o = 1 := by
    rw [Fintype.sum_option, ← iidPrior_sum (n := n) hq]
    change ∑ σ, bad σ + ∑ f, ∑ σ, m f σ = _
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [← hsplit σ, add_comm]
  have hbadmass : ∑ σ, bad σ = noCopyProb n N q := by
    dsimp only [bad]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, noCopyProb, div_eq_mul_inv]
  have hWn : ∀ σ : Fin n → Fin q, ∀ G ∈ (slots n d).powerset, 0 ≤ condLaw d x y σ G :=
    fun σ G hG => condLaw_nonneg' hx hx1 hy hy1 σ hG
  have hconc := chanInfo_concave (univ : Finset (Option (Fin N ↪ Fin n))) (fun o _ => hw0 o) hw1
    (fun o _ => hv0 o) (slots n d).powerset hWn
  rw [hmix, Fintype.sum_option] at hconc
  refine le_trans ?_ hconc
  have hnone : 0 ≤ w none * chanInfo (slots n d).powerset (v none)
      (fun σ G => condLaw d x y σ G) := by
    rcases (hw0 none).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · refine mul_nonneg h.le (chanInfo_nonneg (hv0 none) ?_ hWn)
      change ∑ σ, bad σ / _ = 1
      rw [← Finset.sum_div]
      exact div_self h.ne'
  have hsome (f : Fin N ↪ Fin n) : w (some f) * sbmInfo d (balancedPrior N q) x y ≤
      w (some f) * chanInfo (slots n d).powerset (v (some f)) (fun σ G => condLaw d x y σ G) := by
    rcases (hw0 (some f)).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ h.le
    refine le_trans (le_of_eq ?_) (sbmInfo_pull_le (d := d) (hv0 (some f)) hx hx1 hy hy1 f)
    congr 1
    -- the pushforward is constant on balanced labelings, zero elsewhere, and has mass one
    set P : (Fin N → Fin q) → ℝ := fun τ => ∑ σ with σ ∘ f = τ, v (some f) σ with hP
    have hPb {τ : Fin N → Fin q} (hτ : Balanced τ) :
        P τ = copyWeight f τ * (((q : ℝ) ^ n)⁻¹ / w (some f)) := by
      rw [hP, copyWeight, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσ' := (Finset.mem_filter.mp hσ).2
      change (if Balanced (σ ∘ f) then _ else _) / w (some f) = _
      rw [hσ', if_pos hτ]; ring
    have hPn {τ : Fin N → Fin q} (hτ : ¬ Balanced τ) : P τ = 0 := by
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have hσ' := (Finset.mem_filter.mp hσ).2
      change (if Balanced (σ ∘ f) then _ else _) / w (some f) = 0
      rw [hσ', if_neg hτ, zero_div]
    have hP1 : ∑ τ, P τ = 1 := by
      rw [hP, Finset.sum_fiberwise_of_maps_to (fun σ _ => mem_univ _)]
      change ∑ σ, m f σ / _ = 1
      rw [← Finset.sum_div]
      exact div_self h.ne'
    funext τ
    unfold balancedPrior
    split_ifs with hτ
    · have hsum : ∑ τ', P τ' = (balancedLabelings N q).card * P τ := by
        rw [← Finset.sum_filter_add_sum_filter_not univ Balanced,
          Finset.sum_eq_zero (s := univ.filter fun τ => ¬ Balanced τ)
            fun τ' h' => hPn (Finset.mem_filter.mp h').2, add_zero,
          Finset.sum_congr rfl (g := fun _ => P τ) fun τ' h' => by
            rw [hPb (Finset.mem_filter.mp h').2, hPb hτ,
              copyWeight_const hq f hτ (Finset.mem_filter.mp h').2],
          Finset.sum_const, nsmul_eq_mul]
        rfl
      rw [hP1] at hsum
      exact (eq_inv_of_mul_eq_one_right hsum.symm).symm
    · exact (hPn hτ).symm
  have hmass : ∑ f, w (some f) = 1 - noCopyProb n N q := by
    rw [Fintype.sum_option] at hw1
    have : w none = noCopyProb n N q := hbadmass
    linarith
  rw [← hmass, Finset.sum_mul]
  have := Finset.sum_le_sum fun f (_ : f ∈ (univ : Finset (Fin N ↪ Fin n))) => hsome f
  linarith

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
