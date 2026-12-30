import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.TypeCount

/-! Lemma 2 (random-ordering color hashing). A uniform random total ordering of a finite set `Ω`
is a uniform bijection `π : Ω ≃ Fin |Ω|`; the `π`-first element of a nonempty `S ⊆ Ω` is the one
with the smallest `π`-value. A coloring is a uniform function `c : Ω → {0,1}^ℓ`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {ℓ : ℕ}

/-- Uniform random orderings of `Ω`. -/
abbrev Ord' (Ω : Type) [Fintype Ω] := Ω ≃ Fin (Fintype.card Ω)

instance ord'_nonempty (Ω : Type) [Fintype Ω] : Nonempty (Ord' Ω) := ⟨Fintype.equivFin Ω⟩

/-- The `π`-first element of `S` (the default `d` when `S` is empty). -/
def firstIn (π : Ord' Ω) (S : Finset Ω) (d : Ω) : Ω :=
  if h : S.Nonempty then π.symm ((S.image π).min' (h.image _)) else d

lemma firstIn_mem (π : Ord' Ω) {S : Finset Ω} (h : S.Nonempty) (d : Ω) : firstIn π S d ∈ S := by
  unfold firstIn
  rw [dif_pos h]
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp ((S.image π).min'_mem (h.image _))
  rw [← he, Equiv.symm_apply_apply]; exact hs

lemma firstIn_eq_iff (π : Ord' Ω) {S : Finset Ω} (d : Ω) {g : Ω} (hg : g ∈ S) :
    firstIn π S d = g ↔ ∀ s ∈ S, π g ≤ π s := by
  have hne : S.Nonempty := ⟨g, hg⟩
  unfold firstIn
  rw [dif_pos hne, Equiv.symm_apply_eq]
  constructor
  · intro h s hs
    rw [← h]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem π hs)
  · intro h
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem π hg))
      (Finset.le_min' _ _ _ fun y hy => ?_)
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    exact h s hs

/-- `g` first in a superset is first in a subset containing it. -/
lemma firstIn_of_sub (π : Ord' Ω) {S S' : Finset Ω} (d : Ω) {g : Ω} (hg : g ∈ S) (hS : S ⊆ S')
    (h : firstIn π S' d = g) : firstIn π S d = g := by
  rw [firstIn_eq_iff π d (hS hg)] at h
  rw [firstIn_eq_iff π d hg]
  exact fun s hs => h s (hS hs)

lemma card_first_eq {S : Finset Ω} (d : Ω) {g g' : Ω} (hg : g ∈ S) (hg' : g' ∈ S) :
    (Finset.univ.filter fun π : Ord' Ω => firstIn π S d = g).card =
      (Finset.univ.filter fun π : Ord' Ω => firstIn π S d = g').card := by
  have hsw : ∀ s ∈ S, Equiv.swap g g' s ∈ S := by
    intro s hs
    rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  have key : ∀ π : Ord' Ω, firstIn π S d = g ↔ firstIn ((Equiv.swap g g').trans π) S d = g' := by
    intro π
    rw [firstIn_eq_iff π d hg, firstIn_eq_iff _ d hg']
    simp only [Equiv.trans_apply, Equiv.swap_apply_right]
    constructor
    · intro h s hs; exact h _ (hsw s hs)
    · intro h s hs
      have := h _ (hsw s hs)
      rwa [Equiv.swap_apply_self] at this
  refine Finset.card_bij' (fun π _ => (Equiv.swap g g').trans π)
    (fun π _ => (Equiv.swap g g').trans π) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact (key π).mp hπ
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [key]
    have : (Equiv.swap g g').trans ((Equiv.swap g g').trans π) = π := by
      ext x; simp [Equiv.swap_apply_self]
    rwa [this]
  · intro π _; ext x; simp [Equiv.swap_apply_self]
  · intro π _; ext x; simp [Equiv.swap_apply_self]

/-- Under a uniform ordering, each element of `S` is first with probability `1/|S|`. -/
lemma prob_first {S : Finset Ω} (d : Ω) {g : Ω} (hg : g ∈ S) :
    ((Finset.univ.filter fun π : Ord' Ω => firstIn π S d = g).card : ℝ) =
      Fintype.card (Ord' Ω) / S.card := by
  have hne : S.Nonempty := ⟨g, hg⟩
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Ord' Ω)))
    (t := S) (f := fun π => firstIn π S d) (fun π _ => firstIn_mem π hne d)
  rw [Finset.sum_congr rfl (fun g' hg' => (card_first_eq d hg hg').symm), Finset.sum_const,
    smul_eq_mul, Finset.card_univ] at hpart
  have hS : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  rw [eq_div_iff hS.ne', hpart]
  push_cast; ring

/-- For `w ≠ g`, a uniform coloring has `c w = c g` with probability `1/|M|`. -/
lemma card_color_eq {M : Type} [Fintype M] [DecidableEq M] {w g : Ω} (hwg : w ≠ g) :
    ((Finset.univ.filter fun c : Ω → M => c w = c g).card : ℝ) * Fintype.card M =
      Fintype.card (Ω → M) := by
  let e : {c : Ω → M // c w = c g} × M ≃ (Ω → M) :=
    { toFun := fun p => Function.update p.1.1 w p.2
      invFun := fun c => ⟨⟨Function.update c w (c g), by
          simp [Function.update_of_ne hwg.symm]⟩, c w⟩
      left_inv := by
        rintro ⟨⟨c, hc⟩, m⟩
        simp only [Function.update_self, Prod.mk.injEq, and_true]
        ext x
        simp only [Function.update_of_ne hwg.symm]
        by_cases hx : x = w
        · subst hx; simp [hc]
        · simp [Function.update_of_ne hx]
      right_inv := by
        intro c; ext x
        by_cases hx : x = w
        · subst hx; simp
        · simp [Function.update_of_ne hx] }
  have := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype] at this
  exact_mod_cast this

/-- Tangent-line Jensen: the mean of `1/u` is at least `1/(mean u)`. -/
lemma mean_inv_ge {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → ℝ) (hu : ∀ i, 0 < u i) :
    1 / ((∑ i, u i) / Fintype.card ι) ≤ (∑ i, 1 / u i) / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set v := (∑ i, u i) / Fintype.card ι with hv
  have hv0 : 0 < v := by
    rw [hv]; exact div_pos (Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty) hn
  have tang : ∀ i, 2 / v - u i / v ^ 2 ≤ 1 / u i := by
    intro i
    have := hu i
    rw [div_sub_div _ _ hv0.ne' (by positivity), div_le_div_iff₀ (by positivity) this]
    nlinarith [sq_nonneg (u i - v), sq_nonneg v]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => tang i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div] at hsum
  rw [le_div_iff₀ hn]
  have hsu : ∑ i, u i = v * Fintype.card ι := by rw [hv]; field_simp
  rw [hsu] at hsum
  have : (Fintype.card ι : ℝ) * (2 / v) - v * Fintype.card ι / v ^ 2 = 1 / v * Fintype.card ι := by
    field_simp; ring
  linarith

/-- The seeds of one hashing step: an ordering and an `ℓ`-bit coloring. -/
abbrev HSeed (Ω : Type) [Fintype Ω] (ℓ : ℕ) := Ord' Ω × (Ω → Fin ℓ → Bool)

/-- Alice's choice `w_A`: the `π`-first element of `A`. -/
def hashA (s : HSeed Ω ℓ) (A : Finset Ω) (d : Ω) : Ω := firstIn s.1 A d

/-- Bob's choice `w_B`: the `π`-first element of `B` whose color equals the received color. -/
def hashB (s : HSeed Ω ℓ) (B : Finset Ω) (msg : Fin ℓ → Bool) (d : Ω) : Ω :=
  firstIn s.1 (B.filter fun w => s.2 w = msg) d

/-- **Lemma 2 (random-ordering color hashing).** `P[w_A = w_B ∈ G] ≥ |G| / (|A| + 2^{-ℓ}|B \ A|)`. -/
theorem color_hash {A B G : Finset Ω} (hGA : G ⊆ A) (hGB : G ⊆ B) (hG : G.Nonempty) (ℓ : ℕ)
    (d : Ω) :
    (G.card : ℝ) / (A.card + (2 : ℝ) ^ (-(ℓ : ℝ)) * (B \ A).card) ≤
      ((Finset.univ.filter fun s : HSeed Ω ℓ =>
          hashA s A d = hashB s B (s.2 (hashA s A d)) d ∧ hashA s A d ∈ G).card : ℝ) /
        Fintype.card (HSeed Ω ℓ) := by
  classical
  have hM : (Fintype.card (Fin ℓ → Bool) : ℝ) = 2 ^ ℓ := by simp
  set NP := Fintype.card (Ord' Ω)
  set NC := Fintype.card (Ω → Fin ℓ → Bool)
  have hNP : (0 : ℝ) < NP := by exact_mod_cast Fintype.card_pos
  have hNC : (0 : ℝ) < NC := by exact_mod_cast Fintype.card_pos
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast (hG.mono hGA).card_pos
  set a : ℝ := (A.card : ℝ) with ha
  set D : ℝ := a + (2 : ℝ) ^ (-(ℓ : ℝ)) * (B \ A).card with hD
  have hD0 : 0 < D := by positivity
  -- the number of colliding elements of `B \ A`
  let Nc : (Ω → Fin ℓ → Bool) → Ω → ℕ := fun c g => ((B \ A).filter fun w => c w = c g).card
  -- the events E_g
  let Sg : Ω → (Ω → Fin ℓ → Bool) → Finset Ω := fun g c => A ∪ (B \ A).filter fun w => c w = c g
  let E : Ω → HSeed Ω ℓ → Prop := fun g s => firstIn s.1 (Sg g s.2) d = g
  have hEsub : ∀ g ∈ G, ∀ s, E g s →
      hashA s A d = hashB s B (s.2 (hashA s A d)) d ∧ hashA s A d ∈ G := by
    intro g hg s hs
    have hgA := hGA hg
    have h1 : hashA s A d = g := firstIn_of_sub s.1 d hgA Finset.subset_union_left hs
    refine ⟨?_, h1 ▸ hg⟩
    rw [h1]
    unfold hashB
    symm
    refine firstIn_of_sub s.1 d (S' := Sg g s.2) ?_ ?_ hs
    · simp [hGB hg]
    · intro w hw
      simp only [Finset.mem_filter] at hw
      by_cases hwA : w ∈ A
      · exact Finset.mem_union_left _ hwA
      · exact Finset.mem_union_right _ (by simp [hw.1, hwA, hw.2])
  have hEdisj : ∀ g ∈ G, ∀ g' ∈ G, ∀ s, E g s → E g' s → g = g' := by
    intro g hg g' hg' s h h'
    have h1 : hashA s A d = g := firstIn_of_sub s.1 d (hGA hg) Finset.subset_union_left h
    have h2 : hashA s A d = g' := firstIn_of_sub s.1 d (hGA hg') Finset.subset_union_left h'
    exact h1.symm.trans h2
  have hcount : ∑ g ∈ G, ((Finset.univ.filter (E g)).card : ℝ) ≤
      (Finset.univ.filter fun s : HSeed Ω ℓ =>
          hashA s A d = hashB s B (s.2 (hashA s A d)) d ∧ hashA s A d ∈ G).card := by
    rw [← Nat.cast_sum, ← Finset.card_biUnion]
    · exact_mod_cast Finset.card_le_card fun s hs => by
        obtain ⟨g, hg, hs⟩ := Finset.mem_biUnion.mp hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact hEsub g hg s hs
    · intro g hg g' hg' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro s h h'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
      exact hne (hEdisj g hg g' hg' s h h')
  have hSg_card : ∀ g ∈ G, ∀ c, ((Sg g c).card : ℝ) = a + Nc c g := by
    intro g hg c
    rw [Finset.card_union_of_disjoint]
    · push_cast; rfl
    · rw [Finset.disjoint_left]; intro w hw hw'
      simp only [Finset.mem_filter, Finset.mem_sdiff] at hw'
      exact hw'.1.2 hw
  have hEg : ∀ g ∈ G, ((Finset.univ.filter (E g)).card : ℝ) =
      NP * ∑ c : Ω → Fin ℓ → Bool, 1 / (a + Nc c g) := by
    intro g hg
    have : (Finset.univ.filter (E g)) = Finset.univ.biUnion (fun c : Ω → Fin ℓ → Bool =>
        (Finset.univ.filter fun π : Ord' Ω => firstIn π (Sg g c) d = g).map
          ⟨fun π => (π, c), fun a b h => (Prod.mk.inj h).1⟩) := by
      ext ⟨π, c⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨c, π, h, rfl⟩
      · rintro ⟨c', π', h, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact h
    rw [this, Finset.card_biUnion]
    · push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.card_map, prob_first d (Finset.mem_union_left _ (hGA hg)), hSg_card g hg c]
      ring
    · intro c _ c' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro s h h'
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h h'
      obtain ⟨_, _, rfl⟩ := h
      obtain ⟨_, _, h2⟩ := h'
      exact hne (congrArg Prod.snd h2).symm
  have hmean : ∀ g ∈ G, ∑ c : Ω → Fin ℓ → Bool, (Nc c g : ℝ) = NC * ((B \ A).card / 2 ^ ℓ) := by
    intro g hg
    have : ∀ c : Ω → Fin ℓ → Bool, (Nc c g : ℝ) =
        ∑ w ∈ B \ A, if c w = c g then (1 : ℝ) else 0 := by
      intro c; rw [Finset.sum_boole]
    simp_rw [this]
    rw [Finset.sum_comm]
    have h2 : ∀ w ∈ B \ A, ∑ c : Ω → Fin ℓ → Bool, (if c w = c g then (1 : ℝ) else 0) =
        NC / 2 ^ ℓ := by
      intro w hw
      have hwg : w ≠ g := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hGA hg)
      rw [Finset.sum_boole]
      have := card_color_eq (M := Fin ℓ → Bool) hwg
      rw [hM] at this
      rw [eq_div_iff (by positivity)]
      exact this
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
    ring
  have hjensen : ∀ g ∈ G, 1 / D ≤ (∑ c : Ω → Fin ℓ → Bool, 1 / (a + Nc c g)) / NC := by
    intro g hg
    have := mean_inv_ge (ι := Ω → Fin ℓ → Bool) (fun c => a + Nc c g) (fun c => by positivity)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmean g hg]
      at this
    have e : ((NC : ℝ) * a + NC * ((B \ A).card / 2 ^ ℓ)) / NC = D := by
      rw [hD, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      field_simp
    rw [e] at this
    exact this
  have hcardS : (Fintype.card (HSeed Ω ℓ) : ℝ) = NP * NC := by simp [NP, NC]
  rw [hcardS, le_div_iff₀ (by positivity)]
  refine le_trans ?_ hcount
  rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
  calc (G.card : ℝ) * (NP * NC)
      = ∑ g ∈ G, (NP : ℝ) * NC * 1 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ g ∈ G, (NP : ℝ) * NC * (D * ((∑ c : Ω → Fin ℓ → Bool, 1 / (a + Nc c g)) / NC)) := by
        refine Finset.sum_le_sum fun g hg => ?_
        have := hjensen g hg
        rw [div_le_iff₀ hD0] at this
        have h1 : 1 ≤ D * ((∑ c : Ω → Fin ℓ → Bool, 1 / (a + Nc c g)) / NC) := by
          linarith
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (∑ g ∈ G, ((Finset.univ.filter (E g)).card : ℝ)) * D := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [hEg g hg]
        field_simp

/-- Lemma 2, second form: `≥ |G| / (|A| + 2^{-ℓ}|B|)`. -/
theorem color_hash' {A B G : Finset Ω} (hGA : G ⊆ A) (hGB : G ⊆ B) (hG : G.Nonempty) (ℓ : ℕ)
    (d : Ω) :
    (G.card : ℝ) / (A.card + (2 : ℝ) ^ (-(ℓ : ℝ)) * B.card) ≤
      ((Finset.univ.filter fun s : HSeed Ω ℓ =>
          hashA s A d = hashB s B (s.2 (hashA s A d)) d ∧ hashA s A d ∈ G).card : ℝ) /
        Fintype.card (HSeed Ω ℓ) := by
  refine le_trans ?_ (color_hash hGA hGB hG ℓ d)
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast (hG.mono hGA).card_pos
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : ((B \ A).card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) := by positivity
  nlinarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
