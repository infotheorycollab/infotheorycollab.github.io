import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # PDA–RS Graph Duality, Polynomial Equivalence, and Interior Reduction

Proves:
- **Theorem 1** (`thm:duality`): parts (a), (b), (c).
- **Proposition 1** (`prop:interior`): reduction from PDA subpacketization in the
  interior `(c₀(γ), 4 - 5γ)` to Fox–Huang–Sudakov Theorems 1.4 and 1.5.
-/

namespace InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds

open scoped BigOperators

/-! ## Theorem 1(a): PDA → Bipartite RS Graph -/

/-- The dual bipartite `(F - Z, K)`-RS graph of a `(K, F, Z, S)` PDA. -/
def PDA.toBipartiteRSGraph {K F Z S : ℕ} (P : PDA K F Z S) :
    BipartiteRSGraph (Fin F) (Fin S) (F - Z) K where
  hr := Nat.sub_pos_of_lt P.hZ
  ht := P.hK
  matchings k :=
    (Finset.univ.filter fun p : Fin F × Fin S => P.entry p.1 k = some p.2)
  disjoint k₁ k₂ hne := by
    dsimp only
    rw [Finset.disjoint_left]
    intro ⟨j, s⟩ h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have := (P.c2 j k₁ j k₂ s (by simp [hne]) h₁ h₂).1
    exact this rfl
  left_unique k j s₁ s₂ h₁ h₂ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rw [h₁] at h₂
    exact Option.some.inj h₂
  right_unique k j₁ j₂ s h₁ h₂ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    by_contra hne
    have := (P.c2 j₁ k j₂ k s (by simp [hne]) h₁ h₂).2.1
    exact this rfl
  induced k₁ k₂ j₁ s₁ j₂ s₂ h₁ h₂ h₃ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂ h₃
    by_contra hne
    have hcell : (j₁, k₂) ≠ (j₂, k₁) := by
      intro heq
      exact hne (Prod.mk.inj heq).2
    have hstar := (P.c2 j₁ k₂ j₂ k₁ s₂ hcell h₃ h₂).2.2.1
    rw [h₁] at hstar
    cases hstar
  card_eq k := by
    let nonStar := Finset.univ.filter fun j : Fin F => (P.entry j k).isSome
    have hcard_nonStar : nonStar.card = F - Z := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin F))) (fun j => P.entry j k = none)
      rw [P.c1 k, Finset.card_univ, Fintype.card_fin] at hpart
      have hEq : nonStar = Finset.univ.filter fun j : Fin F => ¬ P.entry j k = none := by
        ext j
        simp [nonStar, Option.isSome_iff_ne_none]
      rw [hEq]
      omega
    rw [← hcard_nonStar]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨j, s⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [nonStar, hp]
    · intro ⟨j₁, s₁⟩ hp₁ ⟨j₂, s₂⟩ hp₂ hEq
      dsimp at hEq
      subst hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rw [hp₁] at hp₂
      cases hp₂
      rfl
    · intro j hj
      simp only [nonStar, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.isSome_iff_exists] at hj
      rcases hj with ⟨s, hs⟩
      exact ⟨(j, s), by simp [hs], rfl⟩

/-- Theorem 1(a): Every `(K, F, Z, S)` PDA with `Z/F ≤ γ < 1` and `S/F ≤ c`
induces a bipartite `(F - Z, K)`-RS graph on `F + S ≤ (1 + c)F` vertices with
`F - Z ≥ max(1, (1 - γ)/(1 + c) * (F + S))`. -/
theorem theorem_duality_a {K F Z S : ℕ} {γ c : ℝ}
    (P : PDA K F Z S) (hZ : (Z : ℝ) / F ≤ γ) (hγ : γ < 1) (hS : (S : ℝ) / F ≤ c) :
    ∃ H : BipartiteRSGraph (Fin F) (Fin S) (F - Z) K,
      ((F + S : ℕ) : ℝ) ≤ (1 + c) * F ∧
      max (1 : ℝ) (((1 - γ) / (1 + c)) * ((F + S : ℕ) : ℝ)) ≤ ((F - Z : ℕ) : ℝ) := by
  refine ⟨P.toBipartiteRSGraph, ?_, ?_⟩
  · have hFpos : (0 : ℝ) < F := Nat.cast_pos.mpr P.hF
    have hSF : (S : ℝ) ≤ c * F := (div_le_iff₀ hFpos).mp hS
    push_cast
    linarith
  · have hFpos : (0 : ℝ) < F := Nat.cast_pos.mpr P.hF
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr P.hS
    have hcpos : 0 < c := lt_of_lt_of_le (div_pos hSpos hFpos) hS
    have h1c : 0 < 1 + c := by linarith
    have hSF : (S : ℝ) ≤ c * F := (div_le_iff₀ hFpos).mp hS
    have hZF : (Z : ℝ) ≤ γ * F := (div_le_iff₀ hFpos).mp hZ
    have hsub : ((F - Z : ℕ) : ℝ) = (F : ℝ) - (Z : ℝ) := Nat.cast_sub P.hZ.le
    apply max_le
    · have : 1 ≤ F - Z := Nat.sub_pos_of_lt P.hZ
      exact_mod_cast this
    · rw [hsub, div_mul_eq_mul_div, div_le_iff₀ h1c]
      push_cast
      have h1 : (1 - γ) * ((F : ℝ) + (S : ℝ)) ≤ (1 - γ) * ((1 + c) * (F : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
      have h2 : (1 - γ) * (F : ℝ) ≤ (F : ℝ) - (Z : ℝ) := by linarith
      nlinarith

/-! ## Theorem 1(b): Bipartite RS Graph & General RS Graph → PDA -/

/-- Theorem 1(b), bipartite direction: Every bipartite `(r, t)`-RS graph on `Fin F × Fin S'`
with `S' ≤ c F` and `1 ≤ r ≤ F` yields a `(t, F, F - r, S)` PDA with `S ≤ S' ≤ c F`
and `Z / F = 1 - r / F`. -/
theorem theorem_duality_b_bipartite {F S' r t : ℕ} {c : ℝ}
    (H : BipartiteRSGraph (Fin F) (Fin S') r t)
    (hF : 0 < F) (hrF : r ≤ F) (hS'c : (S' : ℝ) ≤ c * F) :
    ∃ S : ℕ, S ≤ S' ∧ (S : ℝ) ≤ c * F ∧
      Nonempty (PDA t F (F - r) S) ∧
      ((F - r : ℕ) : ℝ) / F = 1 - (r : ℝ) / F := by
  -- Active symbols: those y ∈ Fin S' that appear in at least one matching
  let active : Finset (Fin S') := Finset.univ.filter fun y => ∃ x, (x, y) ∈ H.edgeSet
  let S := active.card
  have hS_le : S ≤ S' := by
    calc active.card ≤ (Finset.univ : Finset (Fin S')).card := Finset.card_le_univ _
      _ = S' := by simp
  have hS_pos : 0 < S := by
    have hk0 : Fin t := ⟨0, H.ht⟩
    have hne : (H.matchings hk0).Nonempty := Finset.card_pos.mp (by rw [H.card_eq]; exact H.hr)
    rcases hne with ⟨⟨x, y⟩, hxy⟩
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, H.mem_edgeSet.mpr ⟨hk0, hxy⟩⟩⟩
  -- Bijection between active and Fin S
  let e : { y : Fin S' // y ∈ active } ≃ Fin S := (Fintype.equivFinOfCardEq (by simp [S]))
  -- Define PDA entry
  classical
  let entry : Fin F → Fin t → Option (Fin S) := fun j k =>
    if h : ∃ y : Fin S', (j, y) ∈ H.matchings k then
      let y := Classical.choose h
      have hy : (j, y) ∈ H.matchings k := Classical.choose_spec h
      have hact : y ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, H.mem_edgeSet.mpr ⟨k, hy⟩⟩
      some (e ⟨y, hact⟩)
    else
      none
  have hentry_some : ∀ j k s, entry j k = some s ↔
      (j, (e.symm s).1) ∈ H.matchings k := by
    intro j k s
    dsimp only [entry]
    split_ifs with h
    · set y := Classical.choose h
      have hy : (j, y) ∈ H.matchings k := Classical.choose_spec h
      constructor
      · intro hEq
        have hEq' : e ⟨y, _⟩ = s := Option.some.inj hEq
        have : (e.symm s).1 = y := by
          rw [← hEq', Equiv.symm_apply_apply]
        rw [this]
        exact hy
      · intro hs
        have hyEq : y = (e.symm s).1 := H.left_unique k j y (e.symm s).1 hy hs
        have hact : y ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, H.mem_edgeSet.mpr ⟨k, hy⟩⟩
        have hsub : (⟨y, hact⟩ : { y : Fin S' // y ∈ active }) = e.symm s := Subtype.ext hyEq
        congr 1
        rw [hsub, Equiv.apply_symm_apply]
    · constructor
      · intro hEq; cases hEq
      · intro hs; exact (h ⟨(e.symm s).1, hs⟩).elim
  have hentry_none : ∀ j k, entry j k = none ↔ ∀ y, (j, y) ∉ H.matchings k := by
    intro j k
    dsimp only [entry]
    split_ifs with h
    · constructor
      · intro hEq; cases hEq
      · intro hall; rcases h with ⟨y, hy⟩; exact (hall y hy).elim
    · push_neg at h
      exact ⟨fun _ => h, fun _ => rfl⟩
  let P : PDA t F (F - r) S := {
    hK := H.ht
    hF := hF
    hS := hS_pos
    hZ := Nat.sub_lt hF H.hr
    entry := entry
    surj := fun s => by
      have hact := (e.symm s).2
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hact
      rcases hact with ⟨j, hj⟩
      rcases H.mem_edgeSet.mp hj with ⟨k, hk⟩
      exact ⟨j, k, (hentry_some j k s).mpr hk⟩
    c1 := fun k => by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin F))) (fun j => entry j k = none)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hnon : (Finset.univ.filter fun j => ¬ entry j k = none).card = r := by
        rw [← H.card_eq k]
        refine Finset.card_bij (fun j hj =>
          (j, Classical.choose (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [hentry_none] at hj
            push_neg at hj
            exact hj))) ?_ ?_ ?_
        · intro j hj
          exact Classical.choose_spec (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [hentry_none] at hj
            push_neg at hj
            exact hj)
        · intro j₁ _ j₂ _ hEq
          exact (Prod.mk.inj hEq).1
        · intro ⟨j, y⟩ hxy
          refine ⟨j, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hentry_none]
            push_neg
            exact ⟨y, hxy⟩
          · have hy' := Classical.choose_spec (⟨y, hxy⟩ : ∃ y, (j, y) ∈ H.matchings k)
            exact Prod.ext rfl (H.left_unique k j _ y hy' hxy)
      omega
    c2 := fun j₁ k₁ j₂ k₂ s hne h₁ h₂ => by
      rw [hentry_some] at h₁ h₂
      have hk : k₁ ≠ k₂ := by
        intro hEq
        subst hEq
        have hj := H.right_unique k₁ j₁ j₂ (e.symm s).1 h₁ h₂
        subst hj
        exact hne rfl
      have hj : j₁ ≠ j₂ := by
        intro hEq
        subst hEq
        exact Finset.disjoint_left.mp (H.disjoint hk) h₁ h₂
      have hstar₁ : entry j₁ k₂ = none := by
        rw [hentry_none]
        intro y hy
        have := H.induced k₂ k₁ j₁ y j₂ (e.symm s).1 hy h₂ h₁
        exact hk this
      have hstar₂ : entry j₂ k₁ = none := by
        rw [hentry_none]
        intro y hy
        have := H.induced k₁ k₂ j₂ y j₁ (e.symm s).1 hy h₁ h₂
        exact hk this.symm
      exact ⟨hj, hk, hstar₁, hstar₂⟩
  }
  refine ⟨S, hS_le, le_trans (by exact_mod_cast hS_le) hS'c, ⟨P⟩, ?_⟩
  have hFne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.ne'
  rw [Nat.cast_sub hrF, sub_div, div_self hFne]

/-- The bipartite double cover of an `(r, t)`-RS graph on `V` is a bipartite `(2r, t)`-RS graph
on `V × V`. -/
def RSGraph.bipartiteDoubleCover {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    (H : RSGraph V r t) : BipartiteRSGraph V V (2 * r) t where
  hr := Nat.mul_pos (by norm_num) H.hr
  ht := H.ht
  matchings k := Finset.univ.filter fun p : V × V => s(p.1, p.2) ∈ H.matchings k
  disjoint k₁ k₂ hne := by
    dsimp only
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact Finset.disjoint_left.mp (H.disjoint hne) h₁ h₂
  left_unique k u v₁ v₂ h₁ h₂ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    by_contra hne
    have he_ne : s(u, v₁) ≠ s(u, v₂) := by
      intro hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, rfl⟩ | ⟨h1, h2⟩
      · exact hne rfl
      · rw [h2] at h₁
        have hadj : H.G.Adj u u := (H.mem_iff u u).mpr ⟨k, h₁⟩
        exact H.G.loopless.irrefl u hadj
    exact H.is_matching k s(u, v₁) h₁ s(u, v₂) h₂ he_ne u (Sym2.mem_mk_left u v₁) (Sym2.mem_mk_left u v₂)
  right_unique k u₁ u₂ v h₁ h₂ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    by_contra hne
    have he_ne : s(u₁, v) ≠ s(u₂, v) := by
      intro hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, _⟩ | ⟨h1, h2⟩
      · exact hne rfl
      · rw [h1] at h₁
        have hadj : H.G.Adj v v := (H.mem_iff v v).mpr ⟨k, h₁⟩
        exact H.G.loopless.irrefl v hadj
    exact H.is_matching k s(u₁, v) h₁ s(u₂, v) h₂ he_ne v (Sym2.mem_mk_right u₁ v) (Sym2.mem_mk_right u₂ v)
  induced k₁ k₂ u₁ v₁ u₂ v₂ h₁ h₂ h₃ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂ h₃
    have hadj : H.G.Adj u₁ v₂ := (H.mem_iff u₁ v₂).mpr ⟨k₂, h₃⟩
    have hmem : s(u₁, v₂) ∈ H.matchings k₁ :=
      H.is_induced k₁ s(u₁, v₁) h₁ s(u₂, v₂) h₂ u₁ (Sym2.mem_mk_left u₁ v₁) v₂ (Sym2.mem_mk_right u₂ v₂) hadj
    by_contra hne
    exact Finset.disjoint_left.mp (H.disjoint hne) h₃ hmem
  card_eq k := by
    -- Every edge e = s(u, v) ∈ H.matchings k has u ≠ v, so its fiber in V × V has size 2
    let f : V × V → Sym2 V := fun p => s(p.1, p.2)
    have hfib : ∀ e ∈ H.matchings k,
        ((Finset.univ.filter fun p : V × V => s(p.1, p.2) ∈ H.matchings k).filter fun p => f p = e).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by
          intro hEq
          subst hEq
          exact H.G.loopless.irrefl u ((H.mem_iff u u).mpr ⟨k, he⟩)
        have hEqSet : ((Finset.univ.filter fun p : V × V => s(p.1, p.2) ∈ H.matchings k).filter fun p => f p = s(u, v)) =
            {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨by rwa [Sym2.eq_swap], Or.inr ⟨rfl, rfl⟩⟩
        rw [hEqSet, Finset.card_pair]
        intro hEq
        exact huv (Prod.mk.inj hEq).1
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun p : V × V => s(p.1, p.2) ∈ H.matchings k)
      (t := H.matchings k) (f := f) (fun p hp => by simpa [f] using hp)
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, H.card_eq k, smul_eq_mul, mul_comm]

/-- Theorem 1(b), general direction: Every `(r, t)`-RS graph on `n` vertices with `1 ≤ r ≤ n/2`
yields a `(t, n, n - 2r, S)` PDA with `Z/F = 1 - 2r/n` and `S/F ≤ 1`. -/
theorem theorem_duality_b_general {n r t : ℕ}
    (H : RSGraph (Fin n) r t) (h2r : 2 * r ≤ n) :
    ∃ S : ℕ, S ≤ n ∧
      Nonempty (PDA t n (n - 2 * r) S) ∧
      ((n - 2 * r : ℕ) : ℝ) / n = 1 - 2 * (r : ℝ) / n ∧
      (S : ℝ) / n ≤ 1 := by
  have hn : 0 < n := by have := H.hr; omega
  have hS' : (n : ℝ) ≤ 1 * (n : ℝ) := by linarith
  obtain ⟨S, hSn, _, hPDA, hZ⟩ :=
    theorem_duality_b_bipartite H.bipartiteDoubleCover hn h2r hS'
  refine ⟨S, hSn, hPDA, ?_, ?_⟩
  · rw [hZ]; push_cast; ring
  · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hSn)

/-! ## Helper operations on RS graphs and PDAs for Theorem 1(c) and Proposition 1 -/

/-- Trimming an `(r, t)`-RS graph down to `r' ≤ r` edges per matching and `t' ≤ t` matchings
preserves the RS-graph property. -/
noncomputable def RSGraph.trim {V : Type*} [Fintype V] [DecidableEq V] {r t r' t' : ℕ}
    (H : RSGraph V r t) (hr' : 0 < r') (ht' : 0 < t') (hrr : r' ≤ r) (htt : t' ≤ t) :
    RSGraph V r' t' := by
  classical
  have hex : ∀ i : Fin t', ∃ s ⊆ H.matchings ⟨i.1, lt_of_lt_of_le i.2 htt⟩, s.card = r' := fun i =>
    Finset.exists_subset_card_eq (by rw [H.card_eq]; exact hrr)
  let pick : Fin t' → Finset (Sym2 V) := fun i => Classical.choose (hex i)
  have hpick_sub : ∀ i : Fin t', pick i ⊆ H.matchings ⟨i.1, lt_of_lt_of_le i.2 htt⟩ := fun i =>
    (Classical.choose_spec (hex i)).1
  have hpick_card : ∀ i : Fin t', (pick i).card = r' := fun i =>
    (Classical.choose_spec (hex i)).2
  exact {
    hr := hr'
    ht := ht'
    G := {
      Adj := fun u v => ∃ i : Fin t', s(u, v) ∈ pick i
      symm := ⟨fun u v ⟨i, hi⟩ => ⟨i, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun u ⟨i, hi⟩ =>
        H.G.loopless.irrefl u ((H.mem_iff u u).mpr ⟨⟨i.1, lt_of_lt_of_le i.2 htt⟩, hpick_sub i hi⟩)⟩
    }
    matchings := pick
    mem_iff := fun _ _ => Iff.rfl
    disjoint := fun i j hij =>
      (H.disjoint (fun hEq => hij (Fin.ext (by simpa using congrArg Fin.val hEq)))).mono
        (hpick_sub i) (hpick_sub j)
    card_eq := hpick_card
    is_matching := fun i e₁ he₁ e₂ he₂ hne v hv₁ hv₂ =>
      H.is_matching ⟨i.1, lt_of_lt_of_le i.2 htt⟩ e₁ (hpick_sub i he₁) e₂ (hpick_sub i he₂) hne v hv₁ hv₂
    is_induced := fun i e₁ he₁ e₂ he₂ u hu v hv ⟨j, hj⟩ => by
      have hadj : H.G.Adj u v := (H.mem_iff u v).mpr ⟨⟨j.1, lt_of_lt_of_le j.2 htt⟩, hpick_sub j hj⟩
      have hmem := H.is_induced ⟨i.1, lt_of_lt_of_le i.2 htt⟩ e₁ (hpick_sub i he₁) e₂ (hpick_sub i he₂) u hu v hv hadj
      have hji : j = i := by
        by_contra hne
        have hne' : (⟨j.1, lt_of_lt_of_le j.2 htt⟩ : Fin t) ≠ ⟨i.1, lt_of_lt_of_le i.2 htt⟩ :=
          fun hEq => hne (Fin.ext (by simpa using congrArg Fin.val hEq))
        exact Finset.disjoint_left.mp (H.disjoint hne') (hpick_sub j hj) hmem
      subst hji
      exact hj
  }

/-- Taking `q ≥ 1` vertex-disjoint copies of an `(r, t)`-RS graph on `V` and padding with
isolated vertices to reach `n ≥ q * |V|` vertices produces a `(q * r, t)`-RS graph on `Fin n`. -/
theorem RSGraph.disjointCopies_pad {V : Type*} [Fintype V] [DecidableEq V] {r t q n : ℕ}
    (H : RSGraph V r t) (hq : 0 < q) (hn : q * Fintype.card V ≤ n) :
    Nonempty (RSGraph (Fin n) (q * r) t) := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let emb : Fin q × V ↪ Fin n := {
    toFun := fun p => ⟨p.1.1 * Fintype.card V + (eV p.2).1, by
      have h1 : p.1.1 + 1 ≤ q := p.1.2
      have h2 : (eV p.2).1 < Fintype.card V := (eV p.2).2
      calc p.1.1 * Fintype.card V + (eV p.2).1
          < p.1.1 * Fintype.card V + Fintype.card V := by omega
        _ = (p.1.1 + 1) * Fintype.card V := by ring
        _ ≤ q * Fintype.card V := Nat.mul_le_mul_right _ h1
        _ ≤ n := hn⟩
    inj' := fun ⟨a₁, v₁⟩ ⟨a₂, v₂⟩ hEq => by
      have hval : a₁.1 * Fintype.card V + (eV v₁).1 = a₂.1 * Fintype.card V + (eV v₂).1 :=
        congrArg Fin.val hEq
      have hc : 0 < Fintype.card V := Fintype.card_pos_iff.mpr (by
        have hk0 : Fin t := ⟨0, H.ht⟩
        have hne : (H.matchings hk0).Nonempty := Finset.card_pos.mp (by rw [H.card_eq]; exact H.hr)
        rcases hne with ⟨e, _⟩
        exact ⟨e.out.1⟩)
      have ha : a₁.1 = a₂.1 := by
        have h1 : (a₁.1 * Fintype.card V + (eV v₁).1) / Fintype.card V =
            (a₂.1 * Fintype.card V + (eV v₂).1) / Fintype.card V :=
          congrArg (· / Fintype.card V) hval
        rw [add_comm (a₁.1 * Fintype.card V), add_comm (a₂.1 * Fintype.card V),
          Nat.add_mul_div_right _ _ hc, Nat.add_mul_div_right _ _ hc,
          Nat.div_eq_of_lt (eV v₁).2, Nat.div_eq_of_lt (eV v₂).2, zero_add, zero_add] at h1
        exact h1
      have hv : (eV v₁).1 = (eV v₂).1 := by rw [ha] at hval; omega
      exact Prod.ext (Fin.ext ha) (eV.injective (Fin.ext hv))
  }
  let mapEdge (c : Fin q) : Sym2 V ↪ Sym2 (Fin n) :=
    ⟨Sym2.map (fun v => emb (c, v)),
      Sym2.map.injective (fun v₁ v₂ h => (Prod.mk.inj (emb.injective h)).2)⟩
  let M : Fin t → Finset (Sym2 (Fin n)) := fun k =>
    Finset.univ.biUnion fun c : Fin q => (H.matchings k).map (mapEdge c)
  have hcopy_disj : ∀ c₁ c₂ : Fin q, c₁ ≠ c₂ → ∀ k₁ k₂ : Fin t,
      Disjoint ((H.matchings k₁).map (mapEdge c₁)) ((H.matchings k₂).map (mapEdge c₂)) := by
    intro c₁ c₂ hne k₁ k₂
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_map.mp he₁ with ⟨e₁, _, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨e₂, _, hEq⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        change s(emb (c₂, u₂), emb (c₂, v₂)) = s(emb (c₁, u₁), emb (c₁, v₁)) at hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hne (Prod.mk.inj (emb.injective h)).1.symm
  refine ⟨{
    hr := Nat.mul_pos hq H.hr
    ht := H.ht
    G := {
      Adj := fun u v => ∃ k : Fin t, s(u, v) ∈ M k
      symm := ⟨fun u v ⟨k, hk⟩ => ⟨k, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun u ⟨k, hk⟩ => by
        rcases Finset.mem_biUnion.mp hk with ⟨c, _, hc⟩
        rcases Finset.mem_map.mp hc with ⟨e, he, hEq⟩
        induction e using Sym2.ind with
        | _ a b =>
          change s(emb (c, a), emb (c, b)) = s(u, u) at hEq
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hab : a = b := (Prod.mk.inj (emb.injective (h1.trans h2.symm))).2
            subst hab
            exact H.G.loopless.irrefl a ((H.mem_iff a a).mpr ⟨k, he⟩)
          · have hab : a = b := (Prod.mk.inj (emb.injective (h1.trans h2.symm))).2
            subst hab
            exact H.G.loopless.irrefl a ((H.mem_iff a a).mpr ⟨k, he⟩)⟩
    }
    matchings := M
    mem_iff := fun _ _ => Iff.rfl
    disjoint := fun k₁ k₂ hne => by
      dsimp only
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_biUnion.mp he₁ with ⟨c₁, _, hc₁⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨c₂, _, hc₂⟩
      by_cases hc : c₁ = c₂
      · subst hc
        rcases Finset.mem_map.mp hc₁ with ⟨e₁, h1, rfl⟩
        rcases Finset.mem_map.mp hc₂ with ⟨e₂, h2, hEq⟩
        have := (mapEdge c₁).injective hEq
        subst this
        exact Finset.disjoint_left.mp (H.disjoint hne) h1 h2
      · exact Finset.disjoint_left.mp (hcopy_disj c₁ c₂ hc k₁ k₂) hc₁ hc₂
    card_eq := fun k => by
      rw [Finset.card_biUnion (fun c₁ _ c₂ _ hne => hcopy_disj c₁ c₂ hne k k)]
      simp [Finset.card_map, H.card_eq]
    is_matching := fun k e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => by
      rcases Finset.mem_biUnion.mp he₁ with ⟨c₁, _, hc₁⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨c₂, _, hc₂⟩
      rcases Finset.mem_map.mp hc₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_map.mp hc₂ with ⟨a₂, ha₂, rfl⟩
      induction a₁ using Sym2.ind with
      | _ x₁ y₁ =>
        induction a₂ using Sym2.ind with
        | _ x₂ y₂ =>
          change v ∈ s(emb (c₁, x₁), emb (c₁, y₁)) at hv₁
          change v ∈ s(emb (c₂, x₂), emb (c₂, y₂)) at hv₂
          rw [Sym2.mem_iff] at hv₁ hv₂
          have hpair : ∃ u₁ ∈ s(x₁, y₁), ∃ u₂ ∈ s(x₂, y₂), emb (c₁, u₁) = v ∧ emb (c₂, u₂) = v := by
            rcases hv₁ with h1 | h1 <;> rcases hv₂ with h2 | h2
            · exact ⟨x₁, Sym2.mem_mk_left _ _, x₂, Sym2.mem_mk_left _ _, h1.symm, h2.symm⟩
            · exact ⟨x₁, Sym2.mem_mk_left _ _, y₂, Sym2.mem_mk_right _ _, h1.symm, h2.symm⟩
            · exact ⟨y₁, Sym2.mem_mk_right _ _, x₂, Sym2.mem_mk_left _ _, h1.symm, h2.symm⟩
            · exact ⟨y₁, Sym2.mem_mk_right _ _, y₂, Sym2.mem_mk_right _ _, h1.symm, h2.symm⟩
          rcases hpair with ⟨u₁, hu₁, u₂, hu₂, h1, h2⟩
          have hEq := emb.injective (h1.trans h2.symm)
          have hc : c₁ = c₂ := (Prod.mk.inj hEq).1
          have hu : u₁ = u₂ := (Prod.mk.inj hEq).2
          subst hc; subst hu
          have ha_ne : s(x₁, y₁) ≠ s(x₂, y₂) := fun h => hne (by rw [h])
          exact H.is_matching k s(x₁, y₁) ha₁ s(x₂, y₂) ha₂ ha_ne u₁ hu₁ hu₂
    is_induced := fun k e₁ he₁ e₂ he₂ u hu v hv ⟨k', hk'⟩ => by
      rcases Finset.mem_biUnion.mp he₁ with ⟨c₁, _, hc₁⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨c₂, _, hc₂⟩
      rcases Finset.mem_biUnion.mp hk' with ⟨c₃, _, hc₃⟩
      rcases Finset.mem_map.mp hc₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_map.mp hc₂ with ⟨a₂, ha₂, rfl⟩
      rcases Finset.mem_map.mp hc₃ with ⟨a₃, ha₃, hEq₃⟩
      induction a₁ using Sym2.ind with
      | _ x₁ y₁ =>
        induction a₂ using Sym2.ind with
        | _ x₂ y₂ =>
          induction a₃ using Sym2.ind with
          | _ x₃ y₃ =>
            change u ∈ s(emb (c₁, x₁), emb (c₁, y₁)) at hu
            change v ∈ s(emb (c₂, x₂), emb (c₂, y₂)) at hv
            change s(emb (c₃, x₃), emb (c₃, y₃)) = s(u, v) at hEq₃
            rw [Sym2.mem_iff] at hu hv
            rw [Sym2.eq_iff] at hEq₃
            have hu' : ∃ u' ∈ s(x₁, y₁), emb (c₁, u') = u := by
              rcases hu with h | h
              · exact ⟨x₁, Sym2.mem_mk_left _ _, h.symm⟩
              · exact ⟨y₁, Sym2.mem_mk_right _ _, h.symm⟩
            have hv' : ∃ v' ∈ s(x₂, y₂), emb (c₂, v') = v := by
              rcases hv with h | h
              · exact ⟨x₂, Sym2.mem_mk_left _ _, h.symm⟩
              · exact ⟨y₂, Sym2.mem_mk_right _ _, h.symm⟩
            rcases hu' with ⟨u', hu'm, rfl⟩
            rcases hv' with ⟨v', hv'm, rfl⟩
            rcases hEq₃ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hp1 := emb.injective h1
              have hp2 := emb.injective h2
              rcases Prod.mk.inj hp1 with ⟨hc31, hx3u⟩
              rcases Prod.mk.inj hp2 with ⟨hc32, hy3v⟩
              subst hc31; subst hc32; subst hx3u; subst hy3v
              have hadj : H.G.Adj x₃ y₃ := (H.mem_iff x₃ y₃).mpr ⟨k', ha₃⟩
              have hmem := H.is_induced k s(x₁, y₁) ha₁ s(x₂, y₂) ha₂ x₃ hu'm y₃ hv'm hadj
              exact Finset.mem_biUnion.mpr ⟨c₃, Finset.mem_univ _, Finset.mem_map.mpr ⟨s(x₃, y₃), hmem, rfl⟩⟩
            · have hp1 := emb.injective h1
              have hp2 := emb.injective h2
              rcases Prod.mk.inj hp1 with ⟨hc32, hx3v⟩
              rcases Prod.mk.inj hp2 with ⟨hc31, hy3u⟩
              subst hc31; subst hc32; subst hx3v; subst hy3u
              have hadj : H.G.Adj y₃ x₃ := (H.mem_iff y₃ x₃).mpr ⟨k', by rwa [Sym2.eq_swap]⟩
              have hmem := H.is_induced k s(x₁, y₁) ha₁ s(x₂, y₂) ha₂ y₃ hu'm x₃ hv'm hadj
              exact Finset.mem_biUnion.mpr ⟨c₃, Finset.mem_univ _, Finset.mem_map.mpr ⟨s(y₃, x₃), hmem, rfl⟩⟩
  }⟩

/-- Deleting columns from a PDA (retaining `K' ≤ K` columns with `K' > 0` and dropping unused
symbols) preserves `F`, `Z`, and cannot increase `S`. -/
theorem PDA.restrictColumns {K K' F Z S : ℕ} (P : PDA K F Z S) (hK' : 0 < K') (hKK : K' ≤ K) :
    ∃ S' : ℕ, S' ≤ S ∧ Nonempty (PDA K' F Z S') := by
  classical
  let active : Finset (Fin S) := Finset.univ.filter fun s =>
    ∃ (j : Fin F) (k : Fin K'), P.entry j ⟨k.1, lt_of_lt_of_le k.2 hKK⟩ = some s
  let S' := active.card
  have hS'_le : S' ≤ S := by
    calc active.card ≤ (Finset.univ : Finset (Fin S)).card := Finset.card_le_univ _
      _ = S := by simp
  have hS'_pos : 0 < S' := by
    let k0 : Fin K' := ⟨0, hK'⟩
    have hcard : (Finset.univ.filter fun j : Fin F => P.entry j ⟨k0.1, lt_of_lt_of_le k0.2 hKK⟩ = none).card = Z :=
      P.c1 ⟨k0.1, lt_of_lt_of_le k0.2 hKK⟩
    have hlt : (Finset.univ.filter fun j : Fin F => P.entry j ⟨k0.1, lt_of_lt_of_le k0.2 hKK⟩ = none).card <
        (Finset.univ : Finset (Fin F)).card := by
      rw [hcard, Finset.card_univ, Fintype.card_fin]; exact P.hZ
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases hval : P.entry j ⟨k0.1, lt_of_lt_of_le k0.2 hKK⟩ with
    | none => exact (hj hval).elim
    | some s =>
      exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, k0, hval⟩⟩
  let e : { s : Fin S // s ∈ active } ≃ Fin S' := Fintype.equivFinOfCardEq (by simp [S'])
  let entry' : Fin F → Fin K' → Option (Fin S') := fun j k =>
    match h : P.entry j ⟨k.1, lt_of_lt_of_le k.2 hKK⟩ with
    | none => none
    | some s => some (e ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, k, h⟩⟩)
  have hentry'_none : ∀ j k, entry' j k = none ↔ P.entry j ⟨k.1, lt_of_lt_of_le k.2 hKK⟩ = none := by
    intro j k
    dsimp only [entry']
    split <;> simp_all
  have hentry'_some : ∀ j k s', entry' j k = some s' ↔
      P.entry j ⟨k.1, lt_of_lt_of_le k.2 hKK⟩ = some (e.symm s').1 := by
    intro j k s'
    dsimp only [entry']
    split
    · rename_i h
      simp [h]
    · rename_i s h
      simp only [Option.some.injEq, h]
      constructor
      · intro hEq
        rw [← hEq, Equiv.symm_apply_apply]
      · intro hEq
        have hact : s ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, k, h⟩
        have hsub : (⟨s, hact⟩ : { s : Fin S // s ∈ active }) = e.symm s' := Subtype.ext hEq
        rw [hsub, Equiv.apply_symm_apply]
  refine ⟨S', hS'_le, ⟨{
    hK := hK'
    hF := P.hF
    hS := hS'_pos
    hZ := P.hZ
    entry := entry'
    surj := fun s' => by
      have hact := (e.symm s').2
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hact
      rcases hact with ⟨j, k, hjk⟩
      exact ⟨j, k, (hentry'_some j k s').mpr hjk⟩
    c1 := fun k => by
      have : (Finset.univ.filter fun j => entry' j k = none) =
          (Finset.univ.filter fun j => P.entry j ⟨k.1, lt_of_lt_of_le k.2 hKK⟩ = none) := by
        ext j; simp [hentry'_none]
      rw [this]
      exact P.c1 _
    c2 := fun j₁ k₁ j₂ k₂ s' hne h₁ h₂ => by
      rw [hentry'_some] at h₁ h₂
      have hne' : (j₁, (⟨k₁.1, lt_of_lt_of_le k₁.2 hKK⟩ : Fin K)) ≠
          (j₂, (⟨k₂.1, lt_of_lt_of_le k₂.2 hKK⟩ : Fin K)) := by
        intro hEq
        rcases Prod.mk.inj hEq with ⟨rfl, hk⟩
        exact hne (Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hk)))
      have ⟨hj, hk, hs1, hs2⟩ := P.c2 j₁ _ j₂ _ (e.symm s').1 hne' h₁ h₂
      refine ⟨hj, fun hEq => hk (by subst hEq; rfl), (hentry'_none j₁ k₂).mpr hs1,
        (hentry'_none j₂ k₁).mpr hs2⟩
  }⟩⟩

/-! ## Theorem 1(c): Polynomial Subpacketization ↔ Polynomial Linear-Size RS Graphs -/

/-- Theorem 1(c): Polynomial PDA subpacketization `F*_{γ, c}(K) ≤ K^α` for all large `K`
is equivalent to the existence of `(⌈ε n⌉, ⌈n^β⌉)`-RS graphs on `n` vertices for all large `n`. -/
theorem theorem_duality_c :
    (∃ γ c α : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < c ∧ 0 < α ∧
      ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ F : ℕ, FStar γ c K = (F : ENat) ∧ (F : ℝ) ≤ (K : ℝ) ^ α) ↔
    (∃ ε β : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < β ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        Nonempty (RSGraph (Fin n) (Nat.ceil (ε * (n : ℝ))) (Nat.ceil ((n : ℝ) ^ β)))) := by
  constructor
  · -- (⇒)
    rintro ⟨γ, c, α, hγ0, hγ1, hc0, hα0, K₀, hK₀⟩
    let α' : ℝ := max α 1
    have hα'_ge1 : 1 ≤ α' := le_max_right α 1
    have hα'_pos : 0 < α' := by linarith
    let ε₀ : ℝ := (1 - γ) / (1 + c)
    have hε₀_pos : 0 < ε₀ := div_pos (by linarith) (by linarith)
    let ε : ℝ := min (ε₀ / 3) (1 / 4)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hε_le : ε ≤ ε₀ / 3 := min_le_left _ _
    let β : ℝ := 1 / (2 * α')
    have hβ_pos : 0 < β := by positivity
    -- Show that for large n, K = ⌊(n / (2(1+c)))^(1/α')⌋ works
    have h_ev1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) / (2 * (1 + c))) ^ (1 / α'))
        Filter.atTop Filter.atTop := by
      have hdiv : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (2 * (1 + c))) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const (by positivity) tendsto_natCast_atTop_atTop
      exact (tendsto_rpow_atTop (by positivity)).comp hdiv
    have h_ev_ratio : Filter.Tendsto
        (fun n : ℕ => ((n : ℝ) / (2 * (1 + c))) ^ (1 / α') - (n : ℝ) ^ β)
        Filter.atTop Filter.atTop := by
      have hrewrite : ∀ n : ℕ, 0 < (n : ℝ) →
          ((n : ℝ) / (2 * (1 + c))) ^ (1 / α') - (n : ℝ) ^ β =
          (n : ℝ) ^ β * ((1 / (2 * (1 + c))) ^ (1 / α') * (n : ℝ) ^ β - 1) := by
        intro n hn
        have h1 : (n : ℝ) / (2 * (1 + c)) = (1 / (2 * (1 + c))) * (n : ℝ) := by ring
        rw [h1, Real.mul_rpow (by positivity) hn.le]
        have h2 : (n : ℝ) ^ (1 / α') = (n : ℝ) ^ β * (n : ℝ) ^ β := by
          rw [← Real.rpow_add hn]
          congr 1; dsimp [β]; field_simp; ring
        rw [h2]; ring
      have htend : Filter.Tendsto
          (fun n : ℕ => (n : ℝ) ^ β * ((1 / (2 * (1 + c))) ^ (1 / α') * (n : ℝ) ^ β - 1))
          Filter.atTop Filter.atTop := by
        apply Filter.Tendsto.atTop_mul_atTop₀
        · exact (tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop
        · refine Filter.tendsto_atTop_add_const_right _ (-1 : ℝ) ?_
          exact Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos (by positivity) _)
            ((tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop)
      exact htend.congr' (by
        filter_upwards [Filter.eventually_gt_atTop 0] with n hn
        exact (hrewrite n (Nat.cast_pos.mpr hn)).symm)
    have h_ev_all : ∀ᶠ n : ℕ in Filter.atTop,
        ((max K₀ 2 : ℝ) + 1 ≤ ((n : ℝ) / (2 * (1 + c))) ^ (1 / α') ∧
        2 ≤ ((n : ℝ) / (2 * (1 + c))) ^ (1 / α') - (n : ℝ) ^ β) ∧
        1 ≤ (ε₀ / 6) * (n : ℝ) := by
      refine ((h_ev1.eventually_ge_atTop _).and (h_ev_ratio.eventually_ge_atTop 2)).and ?_
      exact (Filter.Tendsto.const_mul_atTop (by positivity)
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    rw [Filter.eventually_atTop] at h_ev_all
    rcases h_ev_all with ⟨n₀, hn₀⟩
    refine ⟨ε, β, hε_pos, hε_half, hβ_pos, max n₀ 2, fun n hn => ?_⟩
    have hn_ge : n ≥ n₀ := le_trans (le_max_left _ _) hn
    have hn_ge2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rcases hn₀ n hn_ge with ⟨⟨hK_big, hK_diff⟩, hεn_big⟩
    let x : ℝ := ((n : ℝ) / (2 * (1 + c))) ^ (1 / α')
    let K : ℕ := Nat.floor x
    have hx_nonneg : 0 ≤ x := by positivity
    have hK_ge_x1 : x - 1 < (K : ℝ) := Nat.sub_one_lt_floor x
    have hK_le_x : (K : ℝ) ≤ x := Nat.floor_le hx_nonneg
    have hK_ge_max : max K₀ 2 ≤ K := by
      have : (max K₀ 2 : ℝ) < (K : ℝ) := by linarith
      exact_mod_cast this.le
    have hK_ge_K0 : K ≥ K₀ := le_trans (le_max_left _ _) hK_ge_max
    have hK_ge2 : 2 ≤ K := le_trans (le_max_right _ _) hK_ge_max
    have hK_ge_ceil : Nat.ceil ((n : ℝ) ^ β) ≤ K := by
      apply Nat.ceil_le.mpr
      linarith
    obtain ⟨F, hFstar, hF_le⟩ := hK₀ K hK_ge_K0
    obtain ⟨F', hFstar', hHas⟩ := exists_hasPDA_of_FStar_ne_top (by rw [hFstar]; exact ENat.coe_ne_top F)
    have hFF' : F' = F := ENat.coe_inj.mp (hFstar'.symm.trans hFstar)
    subst F'
    rcases hHas with ⟨hFpos, Z, S, ⟨P⟩, hZF, hSF⟩
    obtain ⟨H₀, hn0_le, hr0_ge⟩ := theorem_duality_a P hZF hγ1 hSF
    let n₀_v : ℕ := F + S
    have hK_pow : (K : ℝ) ^ α ≤ (K : ℝ) ^ α' := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast (by omega : 1 ≤ K)
      · exact le_max_left α 1
    have hK_pow' : (K : ℝ) ^ α' ≤ (n : ℝ) / (2 * (1 + c)) := by
      calc (K : ℝ) ^ α' ≤ x ^ α' := Real.rpow_le_rpow (Nat.cast_nonneg K) hK_le_x hα'_pos.le
        _ = (n : ℝ) / (2 * (1 + c)) := by
          dsimp [x]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα'_pos.ne', Real.rpow_one]
    have hn0_half : (n₀_v : ℝ) ≤ (n : ℝ) / 2 := by
      calc (n₀_v : ℝ) ≤ (1 + c) * (F : ℝ) := hn0_le
        _ ≤ (1 + c) * (K : ℝ) ^ α := mul_le_mul_of_nonneg_left hF_le (by linarith)
        _ ≤ (1 + c) * (K : ℝ) ^ α' := mul_le_mul_of_nonneg_left hK_pow (by linarith)
        _ ≤ (1 + c) * ((n : ℝ) / (2 * (1 + c))) := mul_le_mul_of_nonneg_left hK_pow' (by linarith)
        _ = (n : ℝ) / 2 := by field_simp
    have hn0_pos : 0 < n₀_v := by omega
    let q : ℕ := n / n₀_v
    have hq_ge2 : 2 ≤ q := by
      rw [Nat.le_div_iff_mul_le hn0_pos]
      have : (2 * n₀_v : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hqn_le : q * n₀_v ≤ n := Nat.div_mul_le_self n n₀_v
    have hqn_gt : (n : ℝ) / 2 < (q * n₀_v : ℝ) := by
      have hdiv : n < (q + 1) * n₀_v := by
        dsimp [q]
        rw [add_mul, one_mul]
        exact Nat.lt_div_mul_add hn0_pos
      have h1 : (n : ℝ) < ((q : ℝ) + 1) * (n₀_v : ℝ) := by exact_mod_cast hdiv
      have h2 : (n : ℝ) - (n₀_v : ℝ) < (q : ℝ) * (n₀_v : ℝ) := by linarith
      linarith
    have hcard_sum : Fintype.card (Fin F ⊕ Fin S) = n₀_v := by simp [n₀_v]
    obtain ⟨H_big⟩ := RSGraph.disjointCopies_pad (n := n) H₀.toRSGraph (by omega : 0 < q) (by rw [hcard_sum]; exact hqn_le)
    have hqr_ge : Nat.ceil (ε * (n : ℝ)) ≤ q * (F - Z) := by
      apply Nat.ceil_le.mpr
      have hr0' : ε₀ * (n₀_v : ℝ) ≤ ((F - Z : ℕ) : ℝ) := le_trans (le_max_right _ _) hr0_ge
      have h1 : ε₀ * ((n : ℝ) / 2) ≤ (q : ℝ) * ((F - Z : ℕ) : ℝ) := by
        calc ε₀ * ((n : ℝ) / 2) ≤ ε₀ * ((q : ℝ) * (n₀_v : ℝ)) := by
              apply mul_le_mul_of_nonneg_left (by exact_mod_cast hqn_gt.le) hε₀_pos.le
          _ = (q : ℝ) * (ε₀ * (n₀_v : ℝ)) := by ring
          _ ≤ (q : ℝ) * ((F - Z : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hr0' (Nat.cast_nonneg q)
      have h2 : ε * (n : ℝ) ≤ (ε₀ / 3) * (n : ℝ) := mul_le_mul_of_nonneg_right hε_le hn_pos.le
      push_cast
      linarith
    have hr'_pos : 0 < Nat.ceil (ε * (n : ℝ)) := Nat.ceil_pos.mpr (mul_pos hε_pos hn_pos)
    have ht'_pos : 0 < Nat.ceil ((n : ℝ) ^ β) := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos β)
    exact ⟨H_big.trim hr'_pos ht'_pos hqr_ge hK_ge_ceil⟩
  · -- (⇐)
    rintro ⟨ε, β, hε0, hε_half, hβ0, n₀, hn₀⟩
    let γ : ℝ := 1 - 2 * ε
    have hγ0 : 0 < γ := by dsimp [γ]; linarith
    have hγ1 : γ < 1 := by dsimp [γ]; linarith
    let α : ℝ := 2 / β
    have hα0 : 0 < α := by positivity
    -- For large K, n = ⌈K^(1/β)⌉ satisfies n ≥ n₀, 2⌈εn⌉ ≤ n, and n ≤ K^α
    have h_ev : ∀ᶠ K : ℕ in Filter.atTop,
        ((n₀ : ℝ) ≤ (K : ℝ) ^ (1 / β) ∧
        2 ≤ (1 - 2 * ε) * (K : ℝ) ^ (1 / β)) ∧
        (K : ℝ) ^ (1 / β) + 1 ≤ (K : ℝ) ^ α := by
      have h1 : Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ (1 / β)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun K : ℕ => (1 - 2 * ε) * (K : ℝ) ^ (1 / β)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by linarith) h1
      have h3 : Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ α - (K : ℝ) ^ (1 / β)) Filter.atTop Filter.atTop := by
        have hrew : ∀ K : ℕ, 0 < (K : ℝ) →
            (K : ℝ) ^ α - (K : ℝ) ^ (1 / β) = (K : ℝ) ^ (1 / β) * ((K : ℝ) ^ (1 / β) - 1) := by
          intro K hK
          have : (K : ℝ) ^ α = (K : ℝ) ^ (1 / β) * (K : ℝ) ^ (1 / β) := by
            rw [← Real.rpow_add hK]; congr 1; dsimp [α]; ring
          rw [this]; ring
        have ht : Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ (1 / β) * ((K : ℝ) ^ (1 / β) - 1))
            Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_atTop₀ h1 (Filter.tendsto_atTop_add_const_right _ (-1 : ℝ) h1)
        exact ht.congr' (by
          filter_upwards [Filter.eventually_gt_atTop 0] with K hK
          exact (hrew K (Nat.cast_pos.mpr hK)).symm)
      refine ((h1.eventually_ge_atTop (n₀ : ℝ)).and (h2.eventually_ge_atTop 2)).and ?_
      filter_upwards [h3.eventually_ge_atTop 1] with K hK
      linarith
    rw [Filter.eventually_atTop] at h_ev
    rcases h_ev with ⟨K₀, hK₀⟩
    refine ⟨γ, 1, α, hγ0, hγ1, zero_lt_one, hα0, max K₀ 2, fun K hK => ?_⟩
    have hK_ge : K ≥ K₀ := le_trans (le_max_left _ _) hK
    have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hK)
    rcases hK₀ K hK_ge with ⟨⟨hn0_le, h2eps⟩, hKpow⟩
    let n : ℕ := Nat.ceil ((K : ℝ) ^ (1 / β))
    have hn_ge_pow : (K : ℝ) ^ (1 / β) ≤ (n : ℝ) := Nat.le_ceil _
    have hn_lt_pow : (n : ℝ) < (K : ℝ) ^ (1 / β) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn_ge_n0 : n₀ ≤ n := by
      have : (n₀ : ℝ) ≤ (n : ℝ) := le_trans hn0_le hn_ge_pow
      exact_mod_cast this
    have hn_pos : 0 < n := by
      have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hK_pos) _) hn_ge_pow
      exact_mod_cast this
    obtain ⟨H⟩ := hn₀ n hn_ge_n0
    have h2r_le : 2 * Nat.ceil (ε * (n : ℝ)) ≤ n := by
      have hceil : (Nat.ceil (ε * (n : ℝ)) : ℝ) < ε * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (2 * Nat.ceil (ε * (n : ℝ)) : ℝ) ≤ (n : ℝ) := by
        have h2 : 2 ≤ (1 - 2 * ε) * (n : ℝ) := le_trans h2eps (mul_le_mul_of_nonneg_left hn_ge_pow (by linarith))
        linarith
      exact_mod_cast h1
    obtain ⟨S, _, ⟨P⟩, hZF, hSF⟩ := theorem_duality_b_general H h2r_le
    have hK_le_t : K ≤ Nat.ceil ((n : ℝ) ^ β) := by
      have h1 : (K : ℝ) ≤ (n : ℝ) ^ β := by
        calc (K : ℝ) = ((K : ℝ) ^ (1 / β)) ^ β := by
              rw [← Real.rpow_mul (Nat.cast_nonneg K), one_div_mul_cancel hβ0.ne', Real.rpow_one]
          _ ≤ (n : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hn_ge_pow hβ0.le
      exact_mod_cast le_trans h1 (Nat.le_ceil ((n : ℝ) ^ β))
    obtain ⟨S', hS'_le, ⟨P'⟩⟩ := P.restrictColumns hK_pos hK_le_t
    have hHas : HasPDA γ 1 K n := by
      refine ⟨hn_pos, n - 2 * Nat.ceil (ε * (n : ℝ)), S', ⟨P'⟩, ?_, ?_⟩
      · rw [hZF]
        have h1 : ε * (n : ℝ) ≤ (Nat.ceil (ε * (n : ℝ)) : ℝ) := Nat.le_ceil _
        have h2 : ε ≤ (Nat.ceil (ε * (n : ℝ)) : ℝ) / (n : ℝ) :=
          (le_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr h1
        have h3 : 2 * (Nat.ceil (ε * (n : ℝ)) : ℝ) / (n : ℝ) =
            2 * ((Nat.ceil (ε * (n : ℝ)) : ℝ) / (n : ℝ)) := mul_div_assoc _ _ _
        dsimp [γ]
        linarith
      · calc (S' : ℝ) / (n : ℝ) ≤ (S : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hS'_le) (Nat.cast_nonneg n)
          _ ≤ 1 := hSF
    have hFstar_le : FStar γ 1 K ≤ (n : ENat) := FStar_le_of_hasPDA hHas
    have hne_top : FStar γ 1 K ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) hFstar_le
    obtain ⟨F, hFstar, _⟩ := exists_hasPDA_of_FStar_ne_top hne_top
    have hFn : F ≤ n := ENat.coe_le_coe.mp (hFstar ▸ hFstar_le)
    refine ⟨F, hFstar, ?_⟩
    calc (F : ℝ) ≤ (n : ℝ) := by exact_mod_cast hFn
      _ ≤ (K : ℝ) ^ (1 / β) + 1 := hn_lt_pow.le
      _ ≤ (K : ℝ) ^ α := hKpow

/-! ## Proposition 1: Interior Superlinear Lower Bounds (Reduction to FHS Thms 1.4–1.5) -/

/-- Cited external hypothesis: Fox–Huang–Sudakov (2017), Theorem 1.4. -/
def FHS_Thm14 : Prop :=
  ∀ η : ℝ, 1 / 5 < η → η < 1 / 4 →
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r t : ℕ,
      η ≤ (r : ℝ) / n → (r : ℝ) / n < 1 / 4 →
      Nonempty (RSGraph (Fin n) r t) →
      (t : ℝ) ≤ C * (n : ℝ) / Real.log (n : ℝ)

/-- Cited external hypothesis: Fox–Huang–Sudakov (2017), Theorem 1.5. -/
def FHS_Thm15 (b : ℝ) : Prop :=
  0 < b ∧ b < 1 / 4 ∧
  ∀ η : ℝ, 1 / 4 - b < η → η < 1 / 4 →
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r t : ℕ,
      η ≤ (r : ℝ) / n → (r : ℝ) / n < 1 / 4 →
      Nonempty (RSGraph (Fin n) r t) →
      (t : ℝ) ≤ ε * (n : ℝ) / Real.log (n : ℝ)

/-- Every `(r, t)`-RS graph on `n` vertices satisfies `t ≤ n^2` (since the `t` matchings are
nonempty and edge-disjoint in a simple graph on `n` vertices). -/
lemma RSGraph.t_le_sq {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    (H : RSGraph V r t) : t ≤ Fintype.card V * Fintype.card V := by
  have hcard : (Finset.univ.biUnion H.matchings).card = t * r := by
    rw [Finset.card_biUnion (fun i _ j _ hij => H.disjoint hij)]
    simp [H.card_eq]
  have hle_sym2 : (Finset.univ.biUnion H.matchings).card ≤ Fintype.card (Sym2 V) :=
    Finset.card_le_univ _
  have hsym2 : Fintype.card (Sym2 V) ≤ Fintype.card V * Fintype.card V := by
    rw [Sym2.card]
    have h := Nat.choose_two_right (Fintype.card V + 1)
    have : (Fintype.card V + 1).choose 2 * 2 = (Fintype.card V + 1) * Fintype.card V := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (Fintype.card V + 1)).two_dvd
    nlinarith [Fintype.card_pos_iff.mpr (by
      have hk0 : Fin t := ⟨0, H.ht⟩
      have hne : (H.matchings hk0).Nonempty := Finset.card_pos.mp (by rw [H.card_eq]; exact H.hr)
      rcases hne with ⟨e, _⟩
      exact ⟨e.out.1⟩)]
  have htr : t ≤ t * r := Nat.le_mul_of_pos_right t H.hr
  omega

/-- Clean asymptotic inversion: if `K ≤ A * n / log n` for `n ≥ 2` and `K ≥ max 2 (A^2 / (log 2)^2)`,
then `n ≥ (1 / (2 * A)) * K * log K`. -/
lemma invert_n_div_log_n_large {A K n : ℝ} (hA : 0 < A) (hK2 : 2 ≤ K) (hn2 : 2 ≤ n)
    (hK_big : (A / Real.log 2) ^ 2 ≤ K) (h : K ≤ A * n / Real.log n) :
    (1 / (2 * A)) * (K * Real.log K) ≤ n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hlogn_pos : 0 < Real.log n := lt_of_lt_of_le hlog2 hlogn
  have hKn : K * Real.log n ≤ A * n := (le_div_iff₀ hlogn_pos).mp h
  have hK_le_n2 : K ≤ n ^ (2 : ℕ) := by
    have h1 : K * Real.log 2 ≤ A * n := le_trans (mul_le_mul_of_nonneg_left hlogn (by linarith)) hKn
    have h2 : K ≤ (A / Real.log 2) * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
    have h3 : K * K ≤ ((A / Real.log 2) * n) ^ 2 := by nlinarith
    have h4 : K * K ≤ K * n ^ (2 : ℕ) := by
      calc K * K ≤ (A / Real.log 2) ^ 2 * n ^ (2 : ℕ) := by nlinarith
        _ ≤ K * n ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hK_big (by positivity)
    nlinarith
  have hlog : Real.log K ≤ 2 * Real.log n := by
    have := Real.log_le_log (by linarith) hK_le_n2
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h1 : K * Real.log K ≤ 2 * A * n := by nlinarith
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- Helper reduction for Proposition 1: given a `(K, F, Z, S)` PDA with `Z/F ≤ γ` and `S/F ≤ c`
where `η = (1 - γ)/(1 + c) ∈ (0, 1/4)`, for sufficiently large `K` its dual RS graph trims to
an `(⌈η n⌉, K)`-RS graph on `n = F + S ≤ (1 + c) F` vertices with `η ≤ ⌈η n⌉ / n < 1/4`. -/
lemma pda_to_trimmed_rs {K F Z S : ℕ} {γ c : ℝ}
    (P : PDA K F Z S) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc0 : 0 < c)
    (hZ : (Z : ℝ) / F ≤ γ) (hS : (S : ℝ) / F ≤ c)
    (hη_lt : (1 - γ) / (1 + c) < 1 / 4)
    (hK_n : 4 / (1 - 4 * ((1 - γ) / (1 + c))) < ((F + S : ℕ) : ℝ)) :
    let n := F + S
    let η := (1 - γ) / (1 + c)
    ((n : ℝ) ≤ (1 + c) * F) ∧
    η ≤ (Nat.ceil (η * (n : ℝ)) : ℝ) / n ∧
    (Nat.ceil (η * (n : ℝ)) : ℝ) / n < 1 / 4 ∧
    Nonempty (RSGraph (Fin n) (Nat.ceil (η * (n : ℝ))) K) := by
  intro n η
  obtain ⟨H, hn_le, hr_ge⟩ := theorem_duality_a P hZ hγ1 hS
  have hη_pos : 0 < η := div_pos (by linarith) (by linarith)
  have hn_pos : 0 < n := by have := P.hF; omega
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hr_ceil : Nat.ceil (η * (n : ℝ)) ≤ F - Z := by
    apply Nat.ceil_le.mpr
    exact le_trans (le_max_right _ _) hr_ge
  have hceil_pos : 0 < Nat.ceil (η * (n : ℝ)) := Nat.ceil_pos.mpr (mul_pos hη_pos hn_posR)
  have hH_fin : Nonempty (RSGraph (Fin n) (F - Z) K) := by
    obtain ⟨H1⟩ := RSGraph.disjointCopies_pad (n := n) H.toRSGraph one_pos (by simp [n])
    simpa [one_mul] using (⟨H1⟩ : Nonempty (RSGraph (Fin n) (1 * (F - Z)) K))
  rcases hH_fin with ⟨Hfin⟩
  have htrimmed := Hfin.trim hceil_pos P.hK hr_ceil le_rfl
  refine ⟨hn_le, ?_, ?_, ⟨htrimmed⟩⟩
  · rw [le_div_iff₀ hn_posR]
    exact Nat.le_ceil (η * (n : ℝ))
  · rw [div_lt_iff₀ hn_posR]
    have hlt : (Nat.ceil (η * (n : ℝ)) : ℝ) < η * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 4 < (n : ℝ) * (1 - 4 * η) := (div_lt_iff₀ (by linarith [hη_lt])).mp hK_n
    linarith

/-- Proposition 1, part 1: Under Fox–Huang–Sudakov Theorem 1.4, for
`γ ∈ ((5 - √5)/10, (5 + √5)/10)` and `c₀(γ) < c < 4 - 5γ`, `F*_{γ, c}(K) = Ω_{γ, c}(K log K)`. -/
theorem proposition_interior_lb (hFHS14 : FHS_Thm14) {γ c : ℝ}
    (hγ_lo : (5 - Real.sqrt 5) / 10 < γ) (hγ_hi : γ < (5 + Real.sqrt 5) / 10)
    (hc_lo : c0 γ < c) (hc_hi : c < 4 - 5 * γ) :
    ∃ C > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ F : ℕ,
      HasPDA γ c K F → C * ((K : ℝ) * Real.log (K : ℝ)) ≤ (F : ℝ) := by
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ < 1 := by linarith
  have hc0_pos : 0 < c0 γ := div_pos (by linarith) hγ0
  have hc0 : 0 < c := lt_trans hc0_pos hc_lo
  let η : ℝ := (1 - γ) / (1 + c)
  have hη_gt : 1 / 5 < η := by
    dsimp [η]
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hη_lt : η < 1 / 4 := by
    dsimp [η]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    have h1 : 1 - γ < c * γ := (div_lt_iff₀ hγ0).mp hc_lo
    have h2 : 1 / γ < 1 + c := by
      rw [div_lt_iff₀ hγ0]; linarith
    have h3 : 4 * (1 - γ) * γ ≤ 1 := by nlinarith [sq_nonneg (2 * γ - 1)]
    have h4 : 4 * (1 - γ) < 1 + c := by
      have : 4 * (1 - γ) * γ < (1 + c) * γ := by nlinarith
      nlinarith
    linarith
  obtain ⟨A, hA_pos, n₀, hn₀⟩ := hFHS14 η hη_gt hη_lt
  let n₁ : ℕ := max (max n₀ 2) (Nat.ceil (4 / (1 - 4 * η)) + 1)
  let K₀ : ℕ := max (max 2 (n₁ * n₁ + 1)) (Nat.ceil ((A / Real.log 2) ^ 2) + 1)
  refine ⟨1 / (2 * A * (1 + c)), by positivity, K₀, fun K hK F hHas => ?_⟩
  rcases hHas with ⟨hFpos, Z, S, ⟨P⟩, hZF, hSF⟩
  let n : ℕ := F + S
  have hn_sq : K ≤ n * n := by
    have hcard : Fintype.card (Fin F ⊕ Fin S) = n := by simp [n]
    have := P.toBipartiteRSGraph.toRSGraph.t_le_sq
    rwa [hcard] at this
  have hn_ge_n1 : n₁ ≤ n := by
    have hK_gt : n₁ * n₁ < K := by
      have : n₁ * n₁ + 1 ≤ K₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    by_contra hlt
    push_neg at hlt
    have : n * n ≤ n₁ * n₁ := Nat.mul_le_mul hlt.le hlt.le
    omega
  have hn_ge_n0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge_n1
  have hn_ge2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge_n1
  have hn_gt_thresh : 4 / (1 - 4 * η) < (n : ℝ) := by
    have h1 : Nat.ceil (4 / (1 - 4 * η)) + 1 ≤ n := le_trans (le_max_right _ _) hn_ge_n1
    have h2 : 4 / (1 - 4 * η) ≤ (Nat.ceil (4 / (1 - 4 * η)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (4 / (1 - 4 * η)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨hn_le_cF, hη_le, hη_lt', hRS⟩ :=
    pda_to_trimmed_rs P hγ0 hγ1 hc0 hZF hSF hη_lt hn_gt_thresh
  have hK_ub : (K : ℝ) ≤ A * (n : ℝ) / Real.log (n : ℝ) :=
    hn₀ n hn_ge_n0 _ K hη_le hη_lt' hRS
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by
    have : 2 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    exact_mod_cast this
  have hK_big : (A / Real.log 2) ^ 2 ≤ (K : ℝ) := by
    have h1 : Nat.ceil ((A / Real.log 2) ^ 2) + 1 ≤ K := le_trans (le_max_right _ _) hK
    have h2 : (A / Real.log 2) ^ 2 ≤ (Nat.ceil ((A / Real.log 2) ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((A / Real.log 2) ^ 2) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
    linarith
  have hn_lb := invert_n_div_log_n_large hA_pos hK2 (by exact_mod_cast hn_ge2) hK_big hK_ub
  have h1c_pos : 0 < 1 + c := by linarith
  calc 1 / (2 * A * (1 + c)) * ((K : ℝ) * Real.log (K : ℝ))
      = (1 / (2 * A) * ((K : ℝ) * Real.log (K : ℝ))) / (1 + c) := by field_simp
    _ ≤ (n : ℝ) / (1 + c) := div_le_div_of_nonneg_right hn_lb h1c_pos.le
    _ ≤ (F : ℝ) := (div_le_iff₀ h1c_pos).mpr (by linarith)

/-- Proposition 1, part 2: Under Fox–Huang–Sudakov Theorem 1.5, whenever
`(1 - γ)/(1 + c) ∈ (1/4 - b, 1/4)`, `F*_{γ, c}(K) = ω(K log K)`. -/
theorem proposition_interior_omega {b : ℝ} (hFHS15 : FHS_Thm15 b) {γ c : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc0 : 0 < c)
    (hη_lo : 1 / 4 - b < (1 - γ) / (1 + c)) (hη_hi : (1 - γ) / (1 + c) < 1 / 4) :
    ∀ M > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ F : ℕ,
      HasPDA γ c K F → M * ((K : ℝ) * Real.log (K : ℝ)) ≤ (F : ℝ) := by
  intro M hM
  let η : ℝ := (1 - γ) / (1 + c)
  let A : ℝ := 1 / (2 * M * (1 + c))
  have hA_pos : 0 < A := by positivity
  obtain ⟨_, _, h15⟩ := hFHS15
  obtain ⟨n₀, hn₀⟩ := h15 η hη_lo hη_hi A hA_pos
  let n₁ : ℕ := max (max n₀ 2) (Nat.ceil (4 / (1 - 4 * η)) + 1)
  let K₀ : ℕ := max (max 2 (n₁ * n₁ + 1)) (Nat.ceil ((A / Real.log 2) ^ 2) + 1)
  refine ⟨K₀, fun K hK F hHas => ?_⟩
  rcases hHas with ⟨hFpos, Z, S, ⟨P⟩, hZF, hSF⟩
  let n : ℕ := F + S
  have hn_sq : K ≤ n * n := by
    have hcard : Fintype.card (Fin F ⊕ Fin S) = n := by simp [n]
    have := P.toBipartiteRSGraph.toRSGraph.t_le_sq
    rwa [hcard] at this
  have hn_ge_n1 : n₁ ≤ n := by
    have hK_gt : n₁ * n₁ < K := by
      have : n₁ * n₁ + 1 ≤ K₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    by_contra hlt
    push_neg at hlt
    have : n * n ≤ n₁ * n₁ := Nat.mul_le_mul hlt.le hlt.le
    omega
  have hn_ge_n0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge_n1
  have hn_ge2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge_n1
  have hn_gt_thresh : 4 / (1 - 4 * η) < (n : ℝ) := by
    have h1 : Nat.ceil (4 / (1 - 4 * η)) + 1 ≤ n := le_trans (le_max_right _ _) hn_ge_n1
    have h2 : 4 / (1 - 4 * η) ≤ (Nat.ceil (4 / (1 - 4 * η)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (4 / (1 - 4 * η)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨hn_le_cF, hη_le, hη_lt', hRS⟩ :=
    pda_to_trimmed_rs P hγ0 hγ1 hc0 hZF hSF hη_hi hn_gt_thresh
  have hK_ub : (K : ℝ) ≤ A * (n : ℝ) / Real.log (n : ℝ) :=
    hn₀ n hn_ge_n0 _ K hη_le hη_lt' hRS
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by
    have : 2 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    exact_mod_cast this
  have hK_big : (A / Real.log 2) ^ 2 ≤ (K : ℝ) := by
    have h1 : Nat.ceil ((A / Real.log 2) ^ 2) + 1 ≤ K := le_trans (le_max_right _ _) hK
    have h2 : (A / Real.log 2) ^ 2 ≤ (Nat.ceil ((A / Real.log 2) ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((A / Real.log 2) ^ 2) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
    linarith
  have hn_lb := invert_n_div_log_n_large hA_pos hK2 (by exact_mod_cast hn_ge2) hK_big hK_ub
  have h1c_pos : 0 < 1 + c := by linarith
  have hM_eq : M = 1 / (2 * A * (1 + c)) := by dsimp [A]; field_simp
  rw [hM_eq]
  calc 1 / (2 * A * (1 + c)) * ((K : ℝ) * Real.log (K : ℝ))
      = (1 / (2 * A) * ((K : ℝ) * Real.log (K : ℝ))) / (1 + c) := by field_simp
    _ ≤ (n : ℝ) / (1 + c) := div_le_div_of_nonneg_right hn_lb h1c_pos.le
    _ ≤ (F : ℝ) := (div_le_iff₀ h1c_pos).mpr (by linarith)

end InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds
