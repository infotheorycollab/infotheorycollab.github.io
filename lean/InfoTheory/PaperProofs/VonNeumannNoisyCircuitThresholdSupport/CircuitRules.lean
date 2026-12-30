import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.CircuitModel

/-!
# Peeling Rules on the Circuit Probability Space

* `tM_drop_or_half` (Phase 1): a maximal fully noised gate `v ∈ B` is dropped with probability
  `1 - η₂` or replaced by its half-noised value with probability `η₂`.
* `tM_open`: a maximal half-noised gate `v ∈ A` is dropped with probability `1 - η₁` or replaced
  by its parents with probability `η₁`.
* `tM_fresh`: a gate `v ∈ A` with fresh parent coordinates `F` (and side-observed coordinates `R`)
  is replaced according to a subset mutual-information inequality of its local channel.
* `tM_terminal`: `∑_i I(U^{(i)}; X_I) ≤ |I| ln 2`.
* `sqSens_le_of_tM`: Pinsker's inequality turns a bound on `tM` at the output gate into a bound on
  the squared sensitivity.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Laws of finitely many coordinates -/

lemma prodBern_congr {κ : Type*} [Fintype κ] [DecidableEq κ] {θ θ' : κ → ℝ} (h : θ = θ')
    (h0 : ∀ k, 0 ≤ θ k) (h1 : ∀ k, θ k ≤ 1) (h0' : ∀ k, 0 ≤ θ' k) (h1' : ∀ k, θ' k ≤ 1) :
    prodBern θ h0 h1 = prodBern θ' h0' h1' := by subst h; rfl

lemma prodBern_map_comp {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (θ : κ → ℝ) (h0 : ∀ k, 0 ≤ θ k) (h1 : ∀ k, θ k ≤ 1) (a : κ' → κ) (ha : Function.Injective a) :
    (prodBern θ h0 h1).map (fun ω => fun t => ω (a t)) =
      prodBern (fun t => θ (a t)) (fun _ => h0 _) (fun _ => h1 _) := by
  classical
  apply probDist_ext; intro b
  rw [map_pmf]
  have hterm : ∀ ω : κ → Bool, (if (fun t => ω (a t)) = b then (prodBern θ h0 h1).pmf ω else 0) =
      ∏ k, (if ∀ t, a t = k → ω k = b t then (if ω k then θ k else 1 - θ k) else 0) := by
    intro ω
    by_cases h : (fun t => ω (a t)) = b
    · rw [if_pos h]
      simp only [prodBern]
      apply Finset.prod_congr rfl; intro k _
      have hc : ∀ t, a t = k → ω k = b t := by intro t ht; rw [← ht, ← h]
      rw [if_pos hc]
    · rw [if_neg h]
      obtain ⟨t, ht⟩ : ∃ t, ω (a t) ≠ b t := by
        by_contra hc; push Not at hc; exact h (funext hc)
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ (a t))
      rw [if_neg]; intro hc; exact ht (hc t rfl)
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (k : κ) (c : Bool) =>
    if ∀ t, a t = k → c = b t then (if c then θ k else 1 - θ k) else 0)]
  symm
  simp only [prodBern]
  apply Fintype.prod_of_injective a ha
  · intro k hk
    have : ∀ c : Bool, (∀ t, a t = k → c = b t) := fun c t ht => absurd ⟨t, ht⟩ hk
    rw [Fintype.sum_bool, if_pos (this true), if_pos (this false)]
    simp
  · intro t
    have : ∀ c : Bool, (∀ t', a t' = a t → c = b t') ↔ c = b t := fun c =>
      ⟨fun h => h t rfl, fun h t' ht' => by rw [ha ht']; exact h⟩
    simp_rw [this]
    cases b t <;> simp

lemma map_congr_support {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) {f f' : α → β}
    (h : ∀ a, P.pmf a ≠ 0 → f a = f' a) : P.map f = P.map f' := by
  classical
  apply probDist_ext; intro b
  rw [map_pmf, map_pmf]
  apply Finset.sum_congr rfl; intro a _
  by_cases ha : P.pmf a = 0
  · simp [ha]
  · rw [h a ha]

lemma prodBern_support {κ : Type*} [Fintype κ] [DecidableEq κ] {θ : κ → ℝ} {h0 : ∀ k, 0 ≤ θ k}
    {h1 : ∀ k, θ k ≤ 1} {ω : κ → Bool} (hω : (prodBern θ h0 h1).pmf ω ≠ 0) {k : κ}
    (hk : θ k = 0) : ω k = false := by
  by_contra h
  apply hω
  simp only [prodBern]
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  simp [Bool.eq_true_of_not_eq_false h, hk]

/-- Two functions of product Bernoulli spaces that are the same function of matching coordinates
have the same law. -/
lemma prodBern_map_match {κ κ' S γ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] [Fintype S] [DecidableEq S] [Fintype γ]
    (θ : κ → ℝ) (h0 : ∀ k, 0 ≤ θ k) (h1 : ∀ k, θ k ≤ 1)
    (θ' : κ' → ℝ) (h0' : ∀ k, 0 ≤ θ' k) (h1' : ∀ k, θ' k ≤ 1)
    (a : S → κ) (a' : S → κ') (ha : Function.Injective a) (ha' : Function.Injective a')
    (hθ : ∀ t, θ (a t) = θ' (a' t)) (f : (κ → Bool) → γ) (f' : (κ' → Bool) → γ)
    (k : (S → Bool) → γ)
    (hf : ∀ ω, (prodBern θ h0 h1).pmf ω ≠ 0 → f ω = k (fun t => ω (a t)))
    (hf' : ∀ ω, (prodBern θ' h0' h1').pmf ω ≠ 0 → f' ω = k (fun t => ω (a' t))) :
    (prodBern θ h0 h1).map f = (prodBern θ' h0' h1').map f' := by
  rw [map_congr_support _ hf, map_congr_support _ hf',
    ← map_map _ (fun ω : κ → Bool => fun t => ω (a t)) k,
    ← map_map _ (fun ω : κ' → Bool => fun t => ω (a' t)) k,
    prodBern_map_comp _ _ _ a ha, prodBern_map_comp _ _ _ a' ha']
  congr 1
  exact prodBern_congr (funext hθ) _ _ _ _

lemma probDist_bool_ext {P Q : ProbDist Bool} (h : P.pmf true = Q.pmf true) : P = Q := by
  have hP := P.sum_one; have hQ := Q.sum_one
  rw [Fintype.sum_bool] at hP hQ
  apply probDist_ext; intro b
  cases b
  · linarith
  · exact h

lemma map_coord_xor {κ : Type*} [Fintype κ] [DecidableEq κ] (θ : κ → ℝ) (h0 : ∀ k, 0 ≤ θ k)
    (h1 : ∀ k, θ k ≤ 1) (k : κ) (y : Bool) :
    (prodBern θ h0 h1).map (fun ω => xor y (ω k)) = bscChannel (θ k) (h0 k) (h1 k) y := by
  rw [← map_map _ (fun ω : κ → Bool => fun _ : Unit => ω k) (fun e => xor y (e ())),
    prodBern_map_comp θ h0 h1 (fun _ : Unit => k) (fun _ _ _ => rfl)]
  apply probDist_bool_ext
  rw [map_pmf, ← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
  cases y <;> simp [prodBern, bscChannel, ProbDist.bernoulli]

/-- Flip probabilities of the local gate experiment: output noise `d₁`, input noise `d₂` on `F`. -/
noncomputable def gateθ {K : ℕ} (F : Finset (Fin K)) (d₁ d₂ : ℝ) : Option (Fin K) → ℝ
  | none => d₁
  | some j => if j ∈ F then d₂ else 0

lemma gateθ_nonneg {K : ℕ} (F : Finset (Fin K)) {d₁ d₂ : ℝ} (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂)
    (o : Option (Fin K)) : 0 ≤ gateθ F d₁ d₂ o := by
  cases o
  · exact h1
  · simp only [gateθ]; split_ifs; exacts [h2, le_rfl]

lemma gateθ_le_one {K : ℕ} (F : Finset (Fin K)) {d₁ d₂ : ℝ} (h1 : d₁ ≤ 1) (h2 : d₂ ≤ 1)
    (o : Option (Fin K)) : gateθ F d₁ d₂ o ≤ 1 := by
  cases o
  · exact h1
  · simp only [gateθ]; split_ifs; exacts [h2, zero_le_one]

/-- The effective gate channel is the law of the gate with explicit independent flips. -/
lemma effectiveGateChannel_eq_map {K : ℕ} (φ : (Fin K → Bool) → Bool) (F : Finset (Fin K))
    (d₁ d₂ : ℝ) (h10 : 0 ≤ d₁) (h11 : d₁ ≤ 1) (h20 : 0 ≤ d₂) (h21 : d₂ ≤ 1) (u : Fin K → Bool) :
    effectiveGateChannel φ F d₁ d₂ h10 h11 h20 h21 u =
      (prodBern (gateθ F d₁ d₂) (gateθ_nonneg F h10 h20) (gateθ_le_one F h11 h21)).map
        (fun e => xor (φ (fun j => xor (u j) (e (some j)))) (e none)) := by
  apply probDist_bool_ext
  rw [map_pmf, ← (Equiv.piOptionEquivProd (β := fun _ : Option (Fin K) => Bool)).symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  simp only [effectiveGateChannel, ProbDist.bernoulli, ↓reduceIte]
  apply Finset.sum_congr rfl; intro e _
  simp only [Equiv.piOptionEquivProd, Equiv.coe_fn_symm_mk, prodBern, Fintype.prod_option, gateθ]
  have hprod : (∏ j : Fin K, if j ∈ F then (if e j then d₂ else 1 - d₂) else (if e j then 0 else 1)) =
      ∏ j : Fin K, if e j = true then (if j ∈ F then d₂ else 0) else 1 - (if j ∈ F then d₂ else 0) := by
    apply Finset.prod_congr rfl; intro j _
    by_cases hj : j ∈ F <;> cases e j <;> simp [hj]
  rw [hprod]
  cases φ (fun j => xor (u j) (e j)) <;> simp <;> ring

/-! ## Phase 1 and ordinary opening -/

lemma familySdpi_bsc {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    FamilySdpi (bscChannel d hd0 (by linarith)) (fun _ : Unit => (1 - 2 * d) ^ 2)
      (fun _ => (id : Bool → Bool)) := by
  intro X _ Q
  have h := bsc_kl_sdpi hd0 hd1 Q
  have hid : Q.map (fun xy => (xy.1, id xy.2)) = Q := by
    classical
    apply probDist_ext; intro b; rw [map_pmf]; simp
  rw [Fintype.sum_unique, hid]
  exact h

/-- **Phase 1.** A maximal gate `v ∈ B`: drop with weight `1 - η₂`, half-noise with weight `η₂`. -/
theorem tM_drop_or_half {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    {σ : FrontierState n G} {v : Fin G} (hv : v ∈ σ.B)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w) :
    tM s C x σ ≤ (1 - s.η₂) * tM s C x ⟨σ.A, σ.B.erase v, σ.I⟩ +
      s.η₂ * tM s C x ⟨insert v σ.A, σ.B.erase v, σ.I⟩ := by
  have h := tM_peel s C x (𝒴 := Bool) (𝒱 := Bool) (ι := Unit) (𝒲 := fun _ => Bool) σ
    ⟨σ.A, σ.B.erase v, σ.I⟩ (fun _ => ⟨insert v σ.A, σ.B.erase v, σ.I⟩) {.n2 v} (by simp)
    (fun i ω => halfV C x i ω v) (fun i ω => wireV C x i ω (gw v))
    (fun _ _ y ω => xor y (ω (.n2 v))) ?_ ?_ ?_ ?_ (fun _ => s.η₂) (fun _ => s.η₂_nonneg)
    (fun _ => id) ?_ ?_ ?_
  · simpa using h
  · intro i
    refine obs_indep C x i _ _ (by simp) (fun a ha => ⟨by simp, fun g hg => ⟨by simp, ?_⟩⟩)
      (fun b hb g hg => ⟨by simp, ?_⟩)
    · simp only [Set.mem_singleton_iff, NC.n2.injEq]
      rintro rfl; exact hmax a (Finset.mem_union_left _ ha) hg
    · simp only [Set.mem_singleton_iff, NC.n2.injEq]
      rintro rfl
      rcases ancW_gate.mp hg with h | h
      · exact (Finset.mem_erase.mp hb).1 h.symm
      · exact hmax b (Finset.mem_union_right _ (Finset.mem_of_mem_erase hb)) h
  · intro i
    refine halfV_indep C x i _ (by simp) v (by simp) (fun g hg => ⟨by simp, ?_⟩)
    simp only [Set.mem_singleton_iff, NC.n2.injEq]
    rintro rfl; exact not_properAnc_self _ hg
  · intro i z y ω ω' hω; dsimp only; rw [hω _ rfl]
  · intro i ω; exact wireV_gate C x i ω v
  · intro i z
    have : (fun y => (circP s).map (fun ω : NC G → Bool => xor y (ω (.n2 v)))) =
        bscChannel s.d₂ s.h20 (by linarith [s.h21]) := by
      funext y; exact map_coord_xor _ _ _ (NC.n2 v) y
    rw [this]; exact familySdpi_bsc s.h20 s.h21
  · intro i ω ω' h hV
    rw [obs_eq_iff] at h ⊢
    refine ⟨h.1, fun g hg => ?_, h.2.2⟩
    by_cases hgv : g = v
    · subst hgv; exact hV
    · exact h.2.1 g (Finset.mem_erase.mpr ⟨hgv, hg⟩)
  · intro _ i ω ω' h
    rw [obs_eq_iff] at h
    rw [obs_eq_iff]
    exact ⟨⟨fun g hg => h.1 g (Finset.mem_insert_of_mem hg), h.2.1, h.2.2⟩,
      h.1 v (Finset.mem_insert_self _ _)⟩

lemma mem_gateParentsOn {n K G : ℕ} {C : BoolCircuit n K G} {v g : Fin G} {S : Finset (Fin K)} :
    g ∈ gateParentsOn C v S ↔ ∃ j ∈ S, pw C v j = gw g := by
  simp only [gateParentsOn, Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun j => and_congr_right fun _ => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

lemma mem_primParentsOn {n K G : ℕ} {C : BoolCircuit n K G} {v : Fin G} {k : Fin n}
    {S : Finset (Fin K)} : k ∈ primParentsOn C v S ↔ ∃ j ∈ S, pw C v j = primW k := by
  simp only [primParentsOn, Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun j => and_congr_right fun _ => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

lemma mem_gateParents {n K G : ℕ} {C : BoolCircuit n K G} {v g : Fin G} :
    g ∈ gateParents C v ↔ ∃ j, pw C v j = gw g := by
  have := mem_gateParentsOn (C := C) (v := v) (g := g) (S := Finset.univ)
  simpa [gateParents, gateParentsOn] using this

lemma mem_primParents {n K G : ℕ} {C : BoolCircuit n K G} {v : Fin G} {k : Fin n} :
    k ∈ primParents C v ↔ ∃ j, pw C v j = primW k := by
  have := mem_primParentsOn (C := C) (v := v) (k := k) (S := Finset.univ)
  simpa [primParents, primParentsOn] using this

/-- **Ordinary opening.** A maximal gate `v ∈ A`: drop with weight `1 - η₁`, replace by all its
parents with weight `η₁`. -/
theorem tM_open {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    {σ : FrontierState n G} {v : Fin G} (hv : v ∈ σ.A) (hvB : v ∉ σ.B)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w) :
    tM s C x σ ≤ (1 - s.η₁) * tM s C x ⟨σ.A.erase v, σ.B, σ.I⟩ +
      s.η₁ * tM s C x ⟨σ.A.erase v, σ.B ∪ gateParents C v, σ.I ∪ primParents C v⟩ := by
  have h := tM_peel s C x (𝒴 := Bool) (𝒱 := Bool) (ι := Unit) (𝒲 := fun _ => Bool) σ
    ⟨σ.A.erase v, σ.B, σ.I⟩
    (fun _ => ⟨σ.A.erase v, σ.B ∪ gateParents C v, σ.I ∪ primParents C v⟩) {.n1 v} (by simp)
    (fun i ω => C.gateFn v (fun j => wireV C x i ω (pw C v j))) (fun i ω => halfV C x i ω v)
    (fun _ _ y ω => xor y (ω (.n1 v))) ?_ ?_ ?_ ?_ (fun _ => s.η₁) (fun _ => s.η₁_nonneg)
    (fun _ => id) ?_ ?_ ?_
  · simpa using h
  · intro i
    refine obs_indep C x i _ _ (by simp) (fun a ha => ⟨?_, fun g hg => ⟨?_, by simp⟩⟩)
      (fun b hb g hg => ⟨?_, by simp⟩)
    · simp only [Set.mem_singleton_iff, NC.n1.injEq]; exact (Finset.mem_erase.mp ha).1
    · simp only [Set.mem_singleton_iff, NC.n1.injEq]
      rintro rfl; exact hmax a (Finset.mem_union_left _ (Finset.mem_of_mem_erase ha)) hg
    · simp only [Set.mem_singleton_iff, NC.n1.injEq]
      rintro rfl
      rcases ancW_gate.mp hg with h | h
      · exact hvB (h ▸ hb)
      · exact hmax b (Finset.mem_union_right _ hb) h
  · intro i ω ω' hω
    dsimp only
    congr 1; funext j
    refine wireV_indep C x i _ (by simp) (pw C v j) (fun g hg => ⟨?_, by simp⟩) ω ω' hω
    simp only [Set.mem_singleton_iff, NC.n1.injEq]
    rintro rfl; exact not_properAnc_self _ (properAnc_of_ancW_pw hg)
  · intro i z y ω ω' hω; dsimp only; rw [hω _ rfl]
  · intro i ω; rfl
  · intro i z
    have : (fun y => (circP s).map (fun ω : NC G → Bool => xor y (ω (.n1 v)))) =
        bscChannel s.d₁ s.h10 (by linarith [s.h11]) := by
      funext y; exact map_coord_xor _ _ _ (NC.n1 v) y
    rw [this]; exact familySdpi_bsc s.h10 s.h11
  · intro i ω ω' h hV
    rw [obs_eq_iff] at h ⊢
    refine ⟨fun g hg => ?_, h.2.1, h.2.2⟩
    by_cases hgv : g = v
    · subst hgv; exact hV
    · exact h.1 g (Finset.mem_erase.mpr ⟨hgv, hg⟩)
  · intro _ i ω ω' h
    rw [obs_eq_iff] at h
    rw [obs_eq_iff]
    refine ⟨⟨h.1, fun g hg => h.2.1 g (Finset.mem_union_left _ hg),
      fun k hk => h.2.2 k (Finset.mem_union_left _ hk)⟩, ?_⟩
    simp only [id]
    congr 1; funext j
    rcases wire_cases (pw C v j) with ⟨k, hk⟩ | ⟨g, hg⟩
    · rw [hk, wireV_prim, wireV_prim]
      exact h.2.2 k (Finset.mem_union_right _ (mem_primParents.mpr ⟨j, hk⟩))
    · rw [hg]; exact h.2.1 g (Finset.mem_union_right _ (mem_gateParents.mpr ⟨j, hg⟩))

/-! ## Fresh-parent peeling -/

/-- Value of parent slot `j` of `v` read off an observation. -/
def knownVal {n K G : ℕ} (C : BoolCircuit n K G) (v : Fin G)
    (z : (Fin G → Bool) × (Fin G → Bool) × (Fin n → Bool)) (j : Fin K) : Bool :=
  if h : (C.inputs v j).1 < n then z.2.2 ⟨(C.inputs v j).1, h⟩
  else z.2.1 ⟨(C.inputs v j).1 - n, by have := (C.inputs v j).2; omega⟩

/-- Parent slot `j` of `v` is already observed in `(B, I)`. -/
def SlotKnown {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G) (v : Fin G)
    (j : Fin K) : Prop :=
  (∃ g ∈ σ.B, pw C v j = gw g) ∨ (∃ k ∈ σ.I, pw C v j = primW k)

lemma knownVal_eq {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (i : Fin n)
    {σ : FrontierState n G} {v : Fin G} {j : Fin K} (h : SlotKnown C σ v j) (ω : NC G → Bool) :
    knownVal C v (obs C x i σ ω) j = wireV C x i ω (pw C v j) := by
  rcases h with ⟨g, hg, hj⟩ | ⟨k, hk, hj⟩
  · have hv : (C.inputs v j).1 = n + g.1 := congrArg Fin.val hj
    unfold knownVal
    rw [dif_neg (by omega), hj]
    have hgg : (⟨(C.inputs v j).1 - n, by have := (C.inputs v j).2; omega⟩ : Fin G) = g :=
      Fin.ext (by simp [hv])
    rw [hgg]; simp [obs, hg]
  · have hv : (C.inputs v j).1 = k.1 := congrArg Fin.val hj
    unfold knownVal
    rw [dif_pos (by omega), hj, wireV_prim]
    have hkk : (⟨(C.inputs v j).1, by omega⟩ : Fin n) = k := Fin.ext hv
    rw [hkk]; simp [obs, hk]

/-- Freshness data for the coordinates `F` of a gate `v`: slot `j ∈ F` is the output of the gate
`u j`; these gates are distinct, unobserved in `B`, have no proper descendant among the other
observed gates, and are not ancestors of any parent of `v`. -/
structure FreshSlots {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G) (v : Fin G)
    (F : Finset (Fin K)) (u : Fin K → Fin G) : Prop where
  wire : ∀ j ∈ F, pw C v j = gw (u j)
  inj : ∀ j ∈ F, ∀ j' ∈ F, u j = u j' → j = j'
  notB : ∀ j ∈ F, u j ∉ σ.B
  noDesc : ∀ j ∈ F, ∀ w ∈ σ.A.erase v ∪ σ.B, ¬ ProperAnc C (u j) w
  noOther : ∀ j ∈ F, ∀ j', j' ∉ F → ¬ AncW C (u j) (pw C v j')
  noSib : ∀ j ∈ F, ∀ j' ∈ F, ¬ ProperAnc C (u j) (u j')

/-- **Fresh-parent peeling.** `v ∈ A` is maximal, the slots `F` are fresh and the slots `R` are
already observed in `B ∪ I`. If for every value `c` of the observed slots the local channel
satisfies the subset inequality with coefficients `α`, then `v` may be replaced by the random
parent subset `S` with weight `α S` (fresh parents enter `A`, the others `B ∪ I`). -/
theorem tM_fresh {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    {σ : FrontierState n G} {v : Fin G} (hv : v ∈ σ.A) (hvB : v ∉ σ.B)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w)
    (F R : Finset (Fin K)) (u : Fin K → Fin G) (hF : FreshSlots C σ v F u)
    (hFR : ∀ j ∈ F, j ∉ R) (hR : ∀ j ∈ R, SlotKnown C σ v j)
    (α : Finset (Fin K) → ℝ) (hα : ∀ S, 0 ≤ α S)
    (hS : ∀ c : Fin K → Bool, FamilySdpi
      (fun y => effectiveGateChannel (C.gateFn v) F s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21'
        (fun j => if j ∈ R then c j else y j)) α
      (fun S => restrictTuple (U := fun _ : Fin K => Bool) S)) :
    tM s C x σ ≤ (1 - ∑ S, α S) * tM s C x ⟨σ.A.erase v, σ.B, σ.I⟩ +
      ∑ S, α S * tM s C x ⟨σ.A.erase v ∪ gateParentsOn C v (S ∩ F),
        σ.B ∪ gateParentsOn C v (S \ F), σ.I ∪ primParentsOn C v (S \ F)⟩ := by
  set N : Set (NC G) := {k | k = .n1 v ∨ ∃ j ∈ F, k = .n2 (u j)} with hN
  have hsel : (.sel : NC G) ∉ N := by simp [hN]
  have hn1 : ∀ g, (.n1 g : NC G) ∉ N ↔ g ≠ v := by intro g; simp [hN]
  have hn2 : ∀ g, (.n2 g : NC G) ∉ N ↔ ∀ j ∈ F, g ≠ u j := by intro g; simp [hN]
  refine tM_peel s C x (𝒴 := Fin K → Bool) (𝒱 := Bool) (ι := Finset (Fin K))
    (𝒲 := fun S => (j : S) → Bool) σ ⟨σ.A.erase v, σ.B, σ.I⟩
    (fun S => ⟨σ.A.erase v ∪ gateParentsOn C v (S ∩ F),
        σ.B ∪ gateParentsOn C v (S \ F), σ.I ∪ primParentsOn C v (S \ F)⟩) N hsel
    (fun i ω j => if j ∈ F then halfV C x i ω (u j) else wireV C x i ω (pw C v j))
    (fun i ω => halfV C x i ω v)
    (fun _ z y ω => xor (C.gateFn v (fun j => if j ∈ F then xor (y j) (ω (.n2 (u j)))
      else if j ∈ R then knownVal C v z j else y j)) (ω (.n1 v)))
    ?_ ?_ ?_ ?_ α hα (fun S => restrictTuple (U := fun _ : Fin K => Bool) S) ?_ ?_ ?_
  · intro i
    refine obs_indep C x i _ N hsel (fun a ha => ⟨(hn1 a).mpr (Finset.mem_erase.mp ha).1,
      fun g hg => ⟨(hn1 g).mpr ?_, (hn2 g).mpr ?_⟩⟩) (fun b hb g hg => ⟨(hn1 g).mpr ?_, (hn2 g).mpr ?_⟩)
    · rintro rfl; exact hmax a (Finset.mem_union_left _ (Finset.mem_of_mem_erase ha)) hg
    · rintro j hj rfl; exact hF.noDesc j hj a (Finset.mem_union_left _ ha) hg
    · rintro rfl
      rcases ancW_gate.mp hg with h | h
      · exact hvB (h ▸ hb)
      · exact hmax b (Finset.mem_union_right _ hb) h
    · rintro j hj rfl
      rcases ancW_gate.mp hg with h | h
      · exact hF.notB j hj (h ▸ hb)
      · exact hF.noDesc j hj b (Finset.mem_union_right _ hb) h
  · intro i ω ω' hω
    funext j
    by_cases hj : j ∈ F
    · simp only [hj, ↓reduceIte]
      have hjv : ProperAnc C (u j) v :=
        Relation.TransGen.single (isDirect_iff.mpr ⟨j, hF.wire j hj⟩)
      refine halfV_indep C x i N hsel (u j) ((hn1 _).mpr ?_)
        (fun g hg => ⟨(hn1 g).mpr ?_, (hn2 g).mpr ?_⟩) ω ω' hω
      · intro h; rw [h] at hjv; exact not_properAnc_self _ hjv
      · rintro rfl; exact not_properAnc_self _ (Relation.TransGen.trans hg hjv)
      · rintro j' hj' rfl; exact hF.noSib j' hj' j hj hg
    · simp only [hj, ↓reduceIte]
      refine wireV_indep C x i N hsel (pw C v j) (fun g hg => ⟨(hn1 g).mpr ?_, (hn2 g).mpr ?_⟩) ω ω' hω
      · rintro rfl; exact not_properAnc_self _ (properAnc_of_ancW_pw hg)
      · rintro j' hj' rfl; exact hF.noOther j' hj' j hj hg
  · intro i z y ω ω' hω
    dsimp only
    rw [hω (.n1 v) (Or.inl rfl)]
    congr 2; funext j
    by_cases hj : j ∈ F
    · simp only [hj, ↓reduceIte]; rw [hω (.n2 (u j)) (Or.inr ⟨j, hj, rfl⟩)]
    · simp only [hj, ↓reduceIte]
  · intro i ω
    change xor _ _ = _
    congr 2; funext j
    by_cases hj : j ∈ F
    · simp only [hj, ↓reduceIte]; rw [hF.wire j hj, wireV_gate]
    · simp only [hj, ↓reduceIte]
      by_cases hjR : j ∈ R
      · simp only [hjR, ↓reduceIte]
        exact (knownVal_eq C x i (σ := ⟨σ.A.erase v, σ.B, σ.I⟩) (hR j hjR) ω).symm
      · simp only [hjR, ↓reduceIte]
  · intro i z
    have hchan : (fun y : Fin K → Bool => (circP s).map (fun ω : NC G → Bool =>
          xor (C.gateFn v (fun j => if j ∈ F then xor (y j) (ω (.n2 (u j)))
            else if j ∈ R then knownVal C v z j else y j)) (ω (.n1 v)))) =
        (fun y => effectiveGateChannel (C.gateFn v) F s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21'
          (fun j => if j ∈ R then knownVal C v z j else y j)) := by
      funext y
      rw [effectiveGateChannel_eq_map]
      let S := {o : Option (Fin K) // ∀ j, o = some j → j ∈ F}
      let a : S → NC G := fun t => match t.1 with
        | none => .n1 v
        | some j => .n2 (u j)
      have ha : Function.Injective a := by
        rintro ⟨o, ho⟩ ⟨o', ho'⟩ h
        cases o <;> cases o' <;> simp only [a] at h
        · rfl
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · rename_i j j'
          have := hF.inj j (ho j rfl) j' (ho' j' rfl) (by simpa using h)
          subst this; rfl
      apply prodBern_map_match (S := S) _ _ _ _ _ _ a Subtype.val ha Subtype.val_injective
        ?_ _ _ (fun e => xor (C.gateFn v (fun j => if h : j ∈ F then
            xor (y j) (e ⟨some j, fun j' hj' => by cases hj'; exact h⟩)
          else if j ∈ R then knownVal C v z j else y j))
          (e ⟨none, fun j' hj' => by cases hj'⟩))
      · intro ω _
        dsimp only [a]
        congr 2
      · intro e he
        dsimp only
        congr 2; funext j
        by_cases hj : j ∈ F
        · simp [hj, hFR j hj]
        · have h0 : e (some j) = false := prodBern_support he (by simp [gateθ, hj])
          simp [hj, h0]
      · rintro ⟨o, ho⟩
        cases o
        · rfl
        · rename_i j; simp [a, ncθ, gateθ, ho j rfl]
    rw [hchan]; exact hS _
  · intro i ω ω' h hV
    rw [obs_eq_iff] at h ⊢
    refine ⟨fun g hg => ?_, h.2.1, h.2.2⟩
    by_cases hgv : g = v
    · subst hgv; exact hV
    · exact h.1 g (Finset.mem_erase.mpr ⟨hgv, hg⟩)
  · intro S i ω ω' h
    rw [obs_eq_iff] at h
    rw [obs_eq_iff]
    refine ⟨⟨fun g hg => h.1 g (Finset.mem_union_left _ hg),
      fun g hg => h.2.1 g (Finset.mem_union_left _ hg),
      fun k hk => h.2.2 k (Finset.mem_union_left _ hk)⟩, ?_⟩
    funext ⟨j, hjS⟩
    simp only [restrictTuple]
    by_cases hj : j ∈ F
    · simp only [hj, ↓reduceIte]
      exact h.1 (u j) (Finset.mem_union_right _ (mem_gateParentsOn.mpr
        ⟨j, Finset.mem_inter.mpr ⟨hjS, hj⟩, hF.wire j hj⟩))
    · simp only [hj, ↓reduceIte]
      have hjd : j ∈ S \ F := Finset.mem_sdiff.mpr ⟨hjS, hj⟩
      rcases wire_cases (pw C v j) with ⟨k, hk⟩ | ⟨g, hg⟩
      · rw [hk, wireV_prim, wireV_prim]
        exact h.2.2 k (Finset.mem_union_right _ (mem_primParentsOn.mpr ⟨j, hjd, hk⟩))
      · rw [hg]
        exact h.2.1 g (Finset.mem_union_right _ (mem_gateParentsOn.mpr ⟨j, hjd, hg⟩))

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
