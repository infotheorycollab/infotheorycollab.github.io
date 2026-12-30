import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Prop2LocalElim
import Mathlib.Data.Nat.Prime.Basic

/-!
# Theorem 5: Doubled Linear Lower Bound for `a = 1, h = 3` and Extremal `r = 3` Sharpening

Formalizes Theorem 5(a)–(b) of `paper/mr-lrc-field-size-bounds/main.tex`:
- (a) For `g ≥ 2, r ≥ 3, (g, r) ≠ (2, 3)`, `q*(gr, r, 3, 1) ≥ (g - 2) C(r, 2) + 3r - 6`,
      and for `r = 4, g ≥ 2`, `q*(4g, 4, 3, 1) ≥ 6g - 5`.
- (b) 5-line parity proof: if `A ⊂ PG(2, q)` has `3g` points (`g ≥ 2`) partitioned into `g`
      matching collinear triples with `3g = q + 3`, then `q = 3` and `g = 2`.
      Consequently, `q*(3g, 3, 3, 1) ≥ 3g - 2` for all `g ≥ 3`.
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

open scoped BigOperators Matrix Classical

section LinearLb

/-- Unique line through two distinct points `p ≠ q` in `PG(2, F)`. -/
def joinLine {F : Type*} [Field F] {p q : PGPoint 2 F} (hpq : p ≠ q) : PGHyperplane 2 F :=
  ⟨p.1 ⊔ q.1, by
    have hinf : p.1 ⊓ q.1 = ⊥ := by
      by_contra hne
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hv, hv0⟩
      have hge1 : 1 ≤ Module.finrank F ↥(p.1 ⊓ q.1) := by
        have hle : Submodule.span F {v} ≤ p.1 ⊓ q.1 := by
          rw [Submodule.span_singleton_le_iff_mem]; exact hv
        have := Submodule.finrank_mono hle
        rwa [finrank_span_singleton hv0] at this
      have hle1 : Module.finrank F ↥(p.1 ⊓ q.1) ≤ 1 := by
        have := Submodule.finrank_mono (inf_le_left (a := p.1) (b := q.1)); rwa [p.2] at this
      have heq1 : Module.finrank F ↥(p.1 ⊓ q.1) = 1 := by omega
      have hp1 : p.1 ⊓ q.1 = p.1 := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [heq1, p.2])
      have hq1 : p.1 ⊓ q.1 = q.1 := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [heq1, q.2])
      exact hpq (Subtype.ext (hp1.symm.trans hq1))
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq p.1 q.1
    rw [hinf, finrank_bot, add_zero, p.2, q.2] at h1
    exact h1⟩

lemma joinLine_eq_of_le {F : Type*} [Field F] {p q : PGPoint 2 F} (hpq : p ≠ q)
    {ℓ : PGHyperplane 2 F} (hp : p.1 ≤ ℓ.1) (hq : q.1 ≤ ℓ.1) :
    joinLine hpq = ℓ :=
  Subtype.ext (Submodule.eq_of_le_of_finrank_eq (sup_le hp hq) (by rw [(joinLine hpq).2, ℓ.2]))

/-- Unique intersection point of two distinct lines `ℓ₁ ≠ ℓ₂` in `PG(2, F)`. -/
def meetPoint {F : Type*} [Field F] {ℓ₁ ℓ₂ : PGHyperplane 2 F} (hne : ℓ₁ ≠ ℓ₂) : PGPoint 2 F :=
  ⟨ℓ₁.1 ⊓ ℓ₂.1, by
    have hsup : ℓ₁.1 ⊔ ℓ₂.1 = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hgt : 2 < Module.finrank F ↥(ℓ₁.1 ⊔ ℓ₂.1) := by
        by_contra hle; push Not at hle
        have h1 : ℓ₁.1 = ℓ₁.1 ⊔ ℓ₂.1 :=
          Submodule.eq_of_le_of_finrank_eq le_sup_left (by
            have hm := Submodule.finrank_mono (le_sup_left : ℓ₁.1 ≤ ℓ₁.1 ⊔ ℓ₂.1)
            rw [ℓ₁.2] at hm ⊢; omega)
        have h2 : ℓ₂.1 = ℓ₁.1 ⊔ ℓ₂.1 :=
          Submodule.eq_of_le_of_finrank_eq le_sup_right (by
            have hm := Submodule.finrank_mono (le_sup_right : ℓ₂.1 ≤ ℓ₁.1 ⊔ ℓ₂.1)
            rw [ℓ₂.2] at hm ⊢; omega)
        exact hne (Subtype.ext (h1.trans h2.symm))
      have hle' : Module.finrank F ↥(ℓ₁.1 ⊔ ℓ₂.1) ≤ 3 := by
        simpa using Submodule.finrank_le (ℓ₁.1 ⊔ ℓ₂.1)
      rw [Module.finrank_fin_fun]; omega
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq ℓ₁.1 ℓ₂.1
    rw [hsup, finrank_top, Module.finrank_fin_fun, ℓ₁.2, ℓ₂.2] at h1
    omega⟩

lemma meetPoint_eq_of_le {F : Type*} [Field F] {ℓ₁ ℓ₂ : PGHyperplane 2 F} (hne : ℓ₁ ≠ ℓ₂)
    {p : PGPoint 2 F} (h1 : p.1 ≤ ℓ₁.1) (h2 : p.1 ≤ ℓ₂.1) :
    meetPoint hne = p :=
  Subtype.ext (Submodule.eq_of_le_of_finrank_eq (le_inf h1 h2) (p.2.trans (meetPoint hne).2.symm)).symm

/-- Number of points on any line `ℓ` in `PG(2, F)` is `q + 1`. -/
lemma card_points_on_line {F : Type*} [Field F] [Fintype F] [Fintype (PGPoint 2 F)]
    (ℓ : PGHyperplane 2 F) :
    (Finset.univ.filter (fun p : PGPoint 2 F => p.1 ≤ ℓ.1)).card = Fintype.card F + 1 := by
  haveI : Fintype (PGHyperplane 2 F) := Fintype.ofFinite _
  have hdual := card_hyperplanes_through_point ((pgDuality 2 F).symm ℓ)
  have hpgD : pgD 2 (Fintype.card F) = Fintype.card F + 1 := by
    simp [pgD, Finset.sum_range_succ, add_comm]
  rw [hpgD] at hdual
  rw [← hdual, ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨p, hp⟩ => ⟨pgDuality 2 F p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hp' : p.1 ≤ ℓ.1 := (Finset.mem_filter.mp hp).2
        exact (pgDuality_le_iff p ℓ).mp hp'⟩⟩
      invFun := fun ⟨π, hπ⟩ => ⟨(pgDuality 2 F).symm π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hπ' : ((pgDuality 2 F).symm ℓ).1 ≤ π.1 := (Finset.mem_filter.mp hπ).2
        rw [pgDuality_le_iff, Equiv.apply_symm_apply]
        exact hπ'⟩⟩
      left_inv := fun ⟨p, _⟩ => Subtype.ext (Equiv.symm_apply_apply _ p)
      right_inv := fun ⟨π, _⟩ => Subtype.ext (Equiv.apply_symm_apply _ π) }

/-- Binomial identity used in Theorem 5(a): `C(r, 2) - C(r - 2, 2) = 2r - 3` for `r ≥ 3`. -/
lemma choose_two_sub_choose_sub_two {r : ℕ} (hr : 3 ≤ r) :
    Nat.choose r 2 = Nat.choose (r - 2) 2 + (2 * r - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_succ_succ k 1, Nat.choose_one_right, Nat.choose_one_right]
  change (k + 1) + (k + k.choose 2) = k.choose 2 + (2 * (k + 2) - 3)
  omega

/-- No integer of the form `6 * k` (`k ≥ 1`) is a prime power (divisible by both 2 and 3). -/
lemma not_isPrimePow_six_mul {k : ℕ} (hk : 1 ≤ k) : ¬ IsPrimePow (6 * k) := by
  rintro ⟨p, n, hp, hn, heq⟩
  have hp_prime : Nat.Prime p := Nat.prime_iff.mpr hp
  have h2dvd : 2 ∣ p ^ n := by rw [heq]; exact ⟨3 * k, by ring⟩
  have h3dvd : 3 ∣ p ^ n := by rw [heq]; exact ⟨2 * k, by ring⟩
  have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  have h3p : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3dvd
  have hp2 : p = 2 := ((hp_prime.eq_one_or_self_of_dvd 2 h2p).resolve_left (by decide)).symm
  rw [hp2] at h3p
  omega

set_option maxHeartbeats 800000 in
/-- **Theorem 5(a)** (Doubled linear lower bound for `a = 1, h = 3`, Eq. (19)):
For `g ≥ 2, r ≥ 3, (g, r) ≠ (2, 3)`, every `(gr, r, 3, 1)` MR-LRC over `F_q` satisfies
`q ≥ (g - 2) * C(r, 2) + 3 * r - 6`. -/
theorem thm5a_doubled_linear_lb {F : Type*} [Field F] [Fintype F] {g r : ℕ}
    (hg : 2 ≤ g) (hr : 3 ≤ r) (hne : ¬ (g = 2 ∧ r = 3))
    {L : Fin g → Matrix (Fin 1) (Fin r) F}
    {G : Fin g → Matrix (Fin 3) (Fin r) F}
    (hMR : IsMRLRC L G) :
    (g - 2) * Nat.choose r 2 + 3 * r - 6 ≤ Fintype.card F := by
  rcases prop2a_scale_all_ones hg hr hne hMR with ⟨G', hMR'⟩
  let v : Fin g → Fin r → (Fin 3 → F) := fun i j t => G' i t j
  have hgeom : LocalElimGeom v := (prop2a_local_elim_iff hg hr hne v).mp hMR'
  letI : Fintype (PGPoint 2 F) := Fintype.ofFinite _
  letI : Fintype (PGHyperplane 2 F) := Fintype.ofFinite _
  let q := Fintype.card F
  let B := Nat.choose r 2
  -- Define `mkDir i S` for a 2-subset `S ∈ univ.powersetCard 2`
  have hdir_dim : ∀ (i : Fin g) (S : Finset (Fin r)), S.card = 2 →
      ∃ u w : Fin r, u ≠ w ∧ S = {u, w} ∧ Module.finrank F (edgeDir v i u w) = 1 := by
    intro i S hS
    rcases Finset.card_eq_two.mp hS with ⟨u, w, huw, rfl⟩
    exact ⟨u, w, huw, rfl, finrank_span_singleton (edgeDir_ne_zero hr hgeom i huw)⟩
  let mkDir : Fin g → {S : Finset (Fin r) // S.card = 2} → PGPoint 2 F := fun i S =>
    let h := hdir_dim i S.1 S.2
    ⟨edgeDir v i h.choose h.choose_spec.choose, h.choose_spec.choose_spec.2.2⟩
  -- `mkDir` only depends on the unordered pair `{u, w}`
  have hdir_symm : ∀ (i : Fin g) (a b : Fin r), edgeDir v i a b = edgeDir v i b a := by
    intro i a b; dsimp [edgeDir]
    apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem]
    · have : v i b - v i a = (-1 : F) • (v i a - v i b) := by module
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · have : v i a - v i b = (-1 : F) • (v i b - v i a) := by module
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hmkDir_eq : ∀ (i : Fin g) (S : {S : Finset (Fin r) // S.card = 2}) (u w : Fin r),
      u ≠ w → S.1 = {u, w} → (mkDir i S).1 = edgeDir v i u w := by
    intro i S u w _ hS
    have hpair_eq : ∀ {a b c d : Fin r}, a ≠ b → ({a, b} : Finset (Fin r)) = {c, d} →
        edgeDir v i a b = edgeDir v i c d := by
      intro a b c d hab hset
      have h1 : a ∈ ({c, d} : Finset (Fin r)) := hset ▸ Finset.mem_insert_self a {b}
      have h2 : b ∈ ({c, d} : Finset (Fin r)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · exact hdir_symm i a b
      · exact absurd rfl hab
    dsimp [mkDir]
    have h := hdir_dim i S.1 S.2
    exact hpair_eq h.choose_spec.choose_spec.1 (h.choose_spec.choose_spec.2.1.symm.trans hS)
  -- `mkDir i` is injective (same proof as `prop2a_edge_dirs_card`)
  have hmkDir_inj : ∀ i : Fin g, Function.Injective (mkDir i) := by
    intro i S₁ S₂ heq
    rcases Finset.card_eq_two.mp S₁.2 with ⟨u1, w1, h1ne, hS1⟩
    rcases Finset.card_eq_two.mp S₂.2 with ⟨u2, w2, h2ne, hS2⟩
    have hsub : edgeDir v i u1 w1 = edgeDir v i u2 w2 := by
      rw [← hmkDir_eq i S₁ u1 w1 h1ne hS1, ← hmkDir_eq i S₂ u2 w2 h2ne hS2, heq]
    apply Subtype.ext; rw [hS1, hS2]
    by_contra hne_set
    have hmem : v i w2 - v i u2 ∈ Submodule.span F {v i w1 - v i u1} := by
      dsimp only [edgeDir] at hsub; rw [hsub]; exact Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
    by_cases hu1 : u1 = u2
    · subst hu1
      have hli := hgeom.no_3_collinear i u1 w1 w2 h1ne h2ne (fun h => hne_set (by rw [h]))
      have := (Fintype.linearIndependent_iff.mp hli) ![α, -1] (by simp [Fin.sum_univ_two, hα]) 1
      simp at this
    · by_cases hu2 : u1 = w2
      · subst hu2
        have hli := hgeom.no_3_collinear i u1 w1 u2 h1ne h2ne.symm (fun h => hne_set (by rw [h, Finset.pair_comm]))
        have := (Fintype.linearIndependent_iff.mp hli) ![α, 1] (by simp [Fin.sum_univ_two, hα]) 1
        simp at this
      · by_cases hw1 : w1 = u2
        · subst hw1
          have hli := hgeom.no_3_collinear i w1 u1 w2 h1ne.symm h2ne hu2
          have := (Fintype.linearIndependent_iff.mp hli) ![α, 1] (by
            have : α • (v i u1 - v i w1) + (1 : F) • (v i w2 - v i w1) = 0 := by
              rw [show v i u1 - v i w1 = -(v i w1 - v i u1) by abel, smul_neg, hα]; module
            simpa [Fin.sum_univ_two] using this) 1
          simp at this
        · by_cases hw2 : w1 = w2
          · subst hw2
            have hli := hgeom.no_3_collinear i w1 u1 u2 h1ne.symm h2ne.symm hu1
            have := (Fintype.linearIndependent_iff.mp hli) ![α, -1] (by
              have : α • (v i u1 - v i w1) + (-1 : F) • (v i u2 - v i w1) = 0 := by
                rw [show v i u1 - v i w1 = -(v i w1 - v i u1) by abel,
                    show v i u2 - v i w1 = -(v i w1 - v i u2) by abel, smul_neg, hα]; module
              simpa [Fin.sum_univ_two] using this) 1
            simp at this
          · have hli := hgeom.no_4_coplanar i u1 w1 u2 w2 h1ne hu1 hu2 hw1 hw2 h2ne
            have := (Fintype.linearIndependent_iff.mp hli) ![α, 1, -1] (by
              have : α • (v i w1 - v i u1) + (1 : F) • (v i u2 - v i u1) + (-1 : F) • (v i w2 - v i u1) = 0 := by
                rw [hα]; module
              simpa [Fin.sum_univ_three] using this) 1
            simp at this
  let P2 : Finset {S : Finset (Fin r) // S.card = 2} :=
    (Finset.univ.powersetCard 2).attach.map ⟨fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩,
      fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let D : Fin g → Finset (PGPoint 2 F) := fun i => P2.image (mkDir i)
  have hD_card : ∀ i : Fin g, (D i).card = B := by
    intro i
    dsimp [D]
    rw [Finset.card_image_of_injective _ (hmkDir_inj i), Finset.card_map, Finset.card_attach,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Cross-group disjointness of `D i`, `D j` (`i ≠ j`)
  have hD_disj : ∀ i j : Fin g, i ≠ j → Disjoint (D i) (D j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rcases Finset.mem_image.mp hpi with ⟨S1, _, rfl⟩
    rcases Finset.mem_image.mp hpj with ⟨S2, _, heq⟩
    rcases Finset.card_eq_two.mp S1.2 with ⟨u1, w1, h1ne, hS1⟩
    rcases Finset.card_eq_two.mp S2.2 with ⟨u2, w2, h2ne, hS2⟩
    -- Pick a third vertex `z ∉ {u1, w1}` in group `i`
    have hne3 : (Finset.univ \ ({u1, w1} : Finset (Fin r))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [Finset.card_pair h1ne, Finset.card_univ, Fintype.card_fin] at this; omega
    rcases hne3 with ⟨z, hz⟩
    have huz : u1 ≠ z := fun h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
    have hwz : w1 ≠ z := fun h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
    have hsub : edgeDir v j u2 w2 = edgeDir v i u1 w1 := by
      rw [← hmkDir_eq j S2 u2 w2 h2ne hS2, ← hmkDir_eq i S1 u1 w1 h1ne hS1, heq]
    have hmem : v j w2 - v j u2 ∈ Submodule.span F {v i w1 - v i u1} := by
      dsimp only [edgeDir] at hsub; rw [← hsub]; exact Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
    have hli := hgeom.face_avoids_other i j hij u1 w1 z h1ne huz hwz u2 w2 h2ne
    have := (Fintype.linearIndependent_iff.mp hli) ![α, 0, -1] (by
      simp [Fin.sum_univ_three, hα]) 2
    simp at this
  -- No line meets three distinct groups `D i, D j, D k`
  have hno3_line : ∀ (ℓ : PGHyperplane 2 F) (i j k : Fin g), i ≠ j → i ≠ k → j ≠ k →
      ∀ p1 ∈ D i, ∀ p2 ∈ D j, ∀ p3 ∈ D k, ¬ (p1.1 ≤ ℓ.1 ∧ p2.1 ≤ ℓ.1 ∧ p3.1 ≤ ℓ.1) := by
    intro ℓ i j k hij hik hjk p1 hp1 p2 hp2 p3 hp3 ⟨h1, h2, h3⟩
    rcases Finset.mem_image.mp hp1 with ⟨S1, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨S2, _, rfl⟩
    rcases Finset.mem_image.mp hp3 with ⟨S3, _, rfl⟩
    rcases Finset.card_eq_two.mp S1.2 with ⟨u1, w1, huw1, hS1⟩
    rcases Finset.card_eq_two.mp S2.2 with ⟨u2, w2, huw2, hS2⟩
    rcases Finset.card_eq_two.mp S3.2 with ⟨u3, w3, huw3, hS3⟩
    rw [hmkDir_eq i S1 u1 w1 huw1 hS1] at h1
    rw [hmkDir_eq j S2 u2 w2 huw2 hS2] at h2
    rw [hmkDir_eq k S3 u3 w3 huw3 hS3] at h3
    have hli := hgeom.no_3_group_collinear i j k hij hik hjk u1 w1 u2 w2 u3 w3 huw1 huw2 huw3
    have hsp_le : Submodule.span F (Set.range ![v i w1 - v i u1, v j w2 - v j u2, v k w3 - v k u3]) ≤ ℓ.1 := by
      rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
      fin_cases idx
      · exact h1 (Submodule.subset_span (Set.mem_singleton _))
      · exact h2 (Submodule.subset_span (Set.mem_singleton _))
      · exact h3 (Submodule.subset_span (Set.mem_singleton _))
    have hdim := Submodule.finrank_mono hsp_le
    rw [finrank_span_eq_card hli, Fintype.card_fin, ℓ.2] at hdim
    omega
  -- For each `i` and each `P ∈ D i`, there are at least `r - 2` distinct face lines through `P` avoiding `⋃_{j ≠ i} D j`
  let D_all : Finset (PGPoint 2 F) := Finset.univ.biUnion D
  have hDall_card : D_all.card = g * B := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hD_disj i j hij)]
    simp [hD_card]
  -- Define mixed lines: lines meeting at least 2 distinct groups (hence EXACTLY 2 distinct groups!)
  let cnt : Fin g → PGHyperplane 2 F → ℕ := fun i ℓ => ((D i).filter (fun p => p.1 ≤ ℓ.1)).card
  let isMixed : PGHyperplane 2 F → Prop := fun ℓ => ∃ i j : Fin g, i ≠ j ∧ 0 < cnt i ℓ ∧ 0 < cnt j ℓ
  -- Through each `P ∈ D i`:
  --   `q + 1` lines through `P` ≥ `(r - 2)` face lines (which have `cnt j ℓ = 0` for all `j ≠ i`)
  --   + `#{ℓ ∋ P | ∃ j ≠ i, 0 < cnt j ℓ}`!
  have hP_lb : ∀ (i : Fin g) (p : PGPoint 2 F), p ∈ D i →
      (r - 2) + (g - 1) * B ≤
        (q + 1) + ∑ ℓ ∈ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => p.1 ≤ ℓ.1 ∧ isMixed ℓ),
          (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1) := by
    intro i p hp
    -- First, the `r - 2` face lines through `p` are distinct and NOT mixed!
    rcases Finset.mem_image.mp hp with ⟨S, _, rfl⟩
    rcases Finset.card_eq_two.mp S.2 with ⟨u, w, huw, hS⟩
    have hface_dim : ∀ z : Fin r, z ∉ ({u, w} : Finset (Fin r)) →
        Module.finrank F (faceLine v i u w z) = 2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hli := hgeom.no_3_collinear i u w z huw (Ne.symm hz.1) (Ne.symm hz.2)
      have hsp : faceLine v i u w z = Submodule.span F (Set.range ![v i w - v i u, v i z - v i u]) := by
        dsimp [faceLine]; congr 1; ext x; simp; tauto
      rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
    let remV := Finset.univ \ ({u, w} : Finset (Fin r))
    let mkF : {z // z ∈ remV} → PGHyperplane 2 F := fun z =>
      ⟨faceLine v i u w z.1, hface_dim z.1 (Finset.mem_sdiff.mp z.2).2⟩
    have hmkF_inj : Function.Injective mkF := by
      intro z1 z2 heq
      by_contra hne_z
      have hz1 := (Finset.mem_sdiff.mp z1.2).2
      have hz2 := (Finset.mem_sdiff.mp z2.2).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz1 hz2
      have hsub : faceLine v i u w z1.1 = faceLine v i u w z2.1 := congrArg Subtype.val heq
      have hmem : v i z2.1 - v i u ∈ faceLine v i u w z1.1 := by
        rw [hsub]; exact Submodule.subset_span (by simp)
      rw [faceLine, Submodule.mem_span_pair] at hmem
      rcases hmem with ⟨α, β, hαβ⟩
      have hli := hgeom.no_4_coplanar i u w z1.1 z2.1 huw (Ne.symm hz1.1) (Ne.symm hz2.1)
        (Ne.symm hz1.2) (Ne.symm hz2.2) (fun h => hne_z (Subtype.ext h))
      have := (Fintype.linearIndependent_iff.mp hli) ![α, β, -1] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hαβ]; module) 2
      simp at this
    let faceLines : Finset (PGHyperplane 2 F) := remV.attach.image mkF
    have hface_card : faceLines.card = r - 2 := by
      rw [Finset.card_image_of_injective _ hmkF_inj, Finset.card_attach, Finset.card_sdiff,
        Finset.inter_univ, Finset.card_pair huw, Finset.card_univ, Fintype.card_fin]
    have hface_sub : faceLines ⊆ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => (mkDir i S).1 ≤ ℓ.1 ∧ ¬ isMixed ℓ) := by
      intro ℓ hℓ
      rcases Finset.mem_image.mp hℓ with ⟨z, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hmkDir_eq i S u w huw hS, edgeDir, Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span (by simp [mkF, faceLine])
      · rintro ⟨i1, i2, hi12, h1pos, h2pos⟩
        -- One of `i1, i2` is `≠ i`, say `j ≠ i`, and `cnt j (mkF z) > 0`, contradicting `face_avoids_other`!
        have hex_j : ∃ j : Fin g, j ≠ i ∧ 0 < cnt j (mkF z) := by
          by_cases h1i : i1 = i
          · exact ⟨i2, h1i ▸ hi12.symm, h2pos⟩
          · exact ⟨i1, h1i, h1pos⟩
        rcases hex_j with ⟨j, hji, hjpos⟩
        rcases Finset.card_pos.mp hjpos with ⟨pj, hpj⟩
        rcases Finset.mem_filter.mp hpj with ⟨hpjD, hpjle⟩
        rcases Finset.mem_image.mp hpjD with ⟨Sj, _, rfl⟩
        rcases Finset.card_eq_two.mp Sj.2 with ⟨u', w', huw', hSj⟩
        rw [hmkDir_eq j Sj u' w' huw' hSj, edgeDir, Submodule.span_singleton_le_iff_mem] at hpjle
        rw [show (mkF z).1 = faceLine v i u w z.1 from rfl, faceLine, Submodule.mem_span_pair] at hpjle
        rcases hpjle with ⟨α, β, hαβ⟩
        have hz := (Finset.mem_sdiff.mp z.2).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have hli := hgeom.face_avoids_other i j hji.symm u w z.1 huw (Ne.symm hz.1) (Ne.symm hz.2) u' w' huw'
        have := (Fintype.linearIndependent_iff.mp hli) ![α, β, -1] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hαβ]; module) 2
        simp at this
    -- Second, every external point `p' ∈ ⋃_{j ≠ i} D j` lies on a unique line `joinLine` through `mkDir i S`,
    -- and that line is mixed (meets `D i` at `mkDir i S` and `D j` at `p'`)!
    let mixP := Finset.univ.filter (fun ℓ : PGHyperplane 2 F => (mkDir i S).1 ≤ ℓ.1 ∧ isMixed ℓ)
    have hdisj_fm : Disjoint faceLines mixP := by
      rw [Finset.disjoint_left]; intro ℓ h1 h2
      exact (Finset.mem_filter.mp (hface_sub h1)).2.2 (Finset.mem_filter.mp h2).2.2
    have hlines_le : faceLines.card + mixP.card ≤ q + 1 := by
      have hsub : faceLines ∪ mixP ⊆ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => (mkDir i S).1 ≤ ℓ.1) := by
        intro ℓ hℓ
        rcases Finset.mem_union.mp hℓ with h1 | h2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hface_sub h1)).2.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_fm, card_hyperplanes_through_point] at hcard
      have hpgD : pgD 2 q = q + 1 := by simp [pgD, Finset.sum_range_succ, add_comm]
      rwa [hpgD] at hcard
    -- Double count external points `p' ∈ ⋃_{j ≠ i} D j` along lines `ℓ ∈ mixP`:
    have hext_eq : ∑ ℓ ∈ mixP, ∑ j ∈ Finset.univ.erase i, cnt j ℓ = (g - 1) * B := by
      have hsum_j : ∀ j ∈ Finset.univ.erase i, ∑ ℓ ∈ mixP, cnt j ℓ = B := by
        intro j hj
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        dsimp [cnt]
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        have hterm : ∀ p' ∈ D j, ∑ ℓ ∈ mixP, (if p'.1 ≤ ℓ.1 then 1 else 0) = 1 := by
          intro p' hp'
          have hne_p : mkDir i S ≠ p' := fun h =>
            Finset.disjoint_left.mp (hD_disj i j hji.symm) hp (h ▸ hp')
          let ℓ0 := joinLine hne_p
          have hℓ0_mem : ℓ0 ∈ mixP := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, le_sup_left, i, j, hji.symm, ?_, ?_⟩
            · exact Finset.card_pos.mpr ⟨mkDir i S, Finset.mem_filter.mpr ⟨hp, le_sup_left⟩⟩
            · exact Finset.card_pos.mpr ⟨p', Finset.mem_filter.mpr ⟨hp', le_sup_right⟩⟩
          rw [Finset.sum_eq_single ℓ0]
          · have hle : p'.1 ≤ ℓ0.1 := le_sup_right
            simp [hle]
          · intro ℓ hℓ hne_ℓ
            have hnot : ¬ (p'.1 ≤ ℓ.1) := fun hle =>
              hne_ℓ (joinLine_eq_of_le hne_p (Finset.mem_filter.mp hℓ).2.1 hle).symm
            simp [hnot]
          · intro h; exact absurd hℓ0_mem h
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one, hD_card j]
      rw [Finset.sum_comm, Finset.sum_congr rfl hsum_j, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    -- Every `ℓ ∈ mixP` has `∑_{j ≠ i} cnt j ℓ ≥ 1`, so `mixP.card + ∑ (ext - 1) = (g - 1) * B`!
    have hmix_ge1 : ∀ ℓ ∈ mixP, 1 ≤ ∑ j ∈ Finset.univ.erase i, cnt j ℓ := by
      intro ℓ hℓ
      rcases (Finset.mem_filter.mp hℓ).2.2 with ⟨i1, i2, hi12, h1pos, h2pos⟩
      by_cases h1i : i1 = i
      · have h2i : i2 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h1i ▸ hi12.symm, Finset.mem_univ _⟩
        exact le_trans (Nat.succ_le_of_lt h2pos) (Finset.single_le_sum (f := fun j => cnt j ℓ) (fun _ _ => Nat.zero_le _) h2i)
      · have h1i' : i1 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ _⟩
        exact le_trans (Nat.succ_le_of_lt h1pos) (Finset.single_le_sum (f := fun j => cnt j ℓ) (fun _ _ => Nat.zero_le _) h1i')
    have hsplit_ext : mixP.card + ∑ ℓ ∈ mixP, (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1) = (g - 1) * B := by
      have h1 : mixP.card = ∑ _ℓ ∈ mixP, 1 := by simp
      rw [h1, ← hext_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have := hmix_ge1 ℓ hℓ; omega
    rw [hface_card] at hlines_le
    dsimp only [mixP] at hsplit_ext hlines_le
    omega
  -- Sum `hP_lb` over all `i : Fin g` and `p ∈ D i`!
  have hsum_all : g * B * ((r - 2) + (g - 1) * B) ≤
      g * B * (q + 1) +
        ∑ i : Fin g, ∑ p ∈ D i,
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => p.1 ≤ ℓ.1 ∧ isMixed ℓ),
            (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun p (hp : p ∈ D i) => hP_lb i p hp
    simp only [Finset.sum_add_distrib, Finset.sum_const, hD_card, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h1
    linarith
  -- Rewrite the triple sum of repetition losses by swapping `ℓ` to the outside!
  have hloss_swap :
      ∑ i : Fin g, ∑ p ∈ D i,
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => p.1 ≤ ℓ.1 ∧ isMixed ℓ),
          (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1) =
      ∑ ℓ ∈ Finset.univ.filter isMixed,
        ∑ i : Fin g, cnt i ℓ * (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1) := by
    have hinner : ∀ i : Fin g,
        ∑ p ∈ D i, ∑ ℓ ∈ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => p.1 ≤ ℓ.1 ∧ isMixed ℓ),
          (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1) =
        ∑ ℓ ∈ Finset.univ.filter isMixed, cnt i ℓ * (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1) := by
      intro i
      have h1 : ∀ p ∈ D i,
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => p.1 ≤ ℓ.1 ∧ isMixed ℓ),
            (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1) =
          ∑ ℓ ∈ Finset.univ.filter isMixed,
            if p.1 ≤ ℓ.1 then (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1) else 0 := by
        intro p _
        rw [← Finset.sum_filter]
        congr 1; ext ℓ; simp [and_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_comm]
  -- For EVERY mixed line `ℓ`, `∑_i cnt i ℓ * (∑_{j ≠ i} cnt j ℓ - 1) ≤ ∑_i cnt i ℓ * (cnt i ℓ - 1)`!
  -- Because `ℓ` meets ONLY two groups `i1 ≠ i2`, so LHS = `k(l - 1) + l(k - 1) ≤ k(k - 1) + l(l - 1)` = RHS!
  have hloss_per_line : ∀ ℓ ∈ Finset.univ.filter isMixed,
      ∑ i : Fin g, cnt i ℓ * (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1) ≤
      ∑ i : Fin g, cnt i ℓ * (cnt i ℓ - 1) := by
    intro ℓ hℓ
    rcases (Finset.mem_filter.mp hℓ).2 with ⟨i1, i2, hi12, h1pos, h2pos⟩
    -- Every other group `m ∉ {i1, i2}` has `cnt m ℓ = 0` by `hno3_line`!
    have hzero : ∀ m : Fin g, m ≠ i1 → m ≠ i2 → cnt m ℓ = 0 := by
      intro m hm1 hm2
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro pm hpm hle
      rcases Finset.card_pos.mp h1pos with ⟨p1, hp1⟩
      rcases Finset.card_pos.mp h2pos with ⟨p2, hp2⟩
      exact hno3_line ℓ i1 i2 m hi12 hm1.symm hm2.symm p1 (Finset.mem_filter.mp hp1).1
        p2 (Finset.mem_filter.mp hp2).1 pm hpm ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2, hle⟩
    have hsum_two : ∀ f : Fin g → ℕ, (∀ m, m ≠ i1 → m ≠ i2 → f m = 0) →
        ∑ i : Fin g, f i = f i1 + f i2 := by
      intro f hf
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩)]
      have hrest : ∑ m ∈ (Finset.univ.erase i1).erase i2, f m = 0 :=
        Finset.sum_eq_zero fun m hm => hf m (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
      rw [hrest, add_zero]
    rw [hsum_two _ (fun m hm1 hm2 => by simp [hzero m hm1 hm2]),
        hsum_two _ (fun m hm1 hm2 => by simp [hzero m hm1 hm2])]
    have he1 : ∑ j ∈ Finset.univ.erase i1, cnt j ℓ = cnt i2 ℓ := by
      rw [Finset.sum_eq_single i2]
      · intro m hm hm2; exact hzero m (Finset.ne_of_mem_erase hm) hm2
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩) h
    have he2 : ∑ j ∈ Finset.univ.erase i2, cnt j ℓ = cnt i1 ℓ := by
      rw [Finset.sum_eq_single i1]
      · intro m hm hm1; exact hzero m hm1 (Finset.ne_of_mem_erase hm)
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hi12, Finset.mem_univ i1⟩) h
    rw [he1, he2]
    set k := cnt i1 ℓ
    set l := cnt i2 ℓ
    have hZ : (k : ℤ) * ((l : ℤ) - 1) + (l : ℤ) * ((k : ℤ) - 1) ≤
        (k : ℤ) * ((k : ℤ) - 1) + (l : ℤ) * ((l : ℤ) - 1) := by nlinarith [sq_nonneg ((k : ℤ) - (l : ℤ))]
    have h1 : ((k * (l - 1) + l * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((l : ℤ) - 1) + (l : ℤ) * ((k : ℤ) - 1) := by
      push_cast [Nat.cast_sub h1pos, Nat.cast_sub h2pos]; ring
    have h2 : ((k * (k - 1) + l * (l - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) + (l : ℤ) * ((l : ℤ) - 1) := by
      push_cast [Nat.cast_sub h1pos, Nat.cast_sub h2pos]; ring
    exact_mod_cast (by linarith : ((k * (l - 1) + l * (k - 1) : ℕ) : ℤ) ≤ ((k * (k - 1) + l * (l - 1) : ℕ) : ℤ))
  -- Bound `∑_{ℓ mixed} cnt i ℓ * (cnt i ℓ - 1) ≤ B * C(r - 2, 2)` for each group `i`!
  have hgroup_disj_pairs : ∀ i : Fin g,
      ∑ ℓ ∈ Finset.univ.filter isMixed, cnt i ℓ * (cnt i ℓ - 1) ≤ B * Nat.choose (r - 2) 2 := by
    intro i
    -- Each `cnt i ℓ * (cnt i ℓ - 1)` is the number of ordered pairs `(S1, S2)` of distinct 2-subsets in `P2`
    -- whose directions both lie on `ℓ`!
    let pairsOn : PGHyperplane 2 F → Finset ({S : Finset (Fin r) // S.card = 2} × {S : Finset (Fin r) // S.card = 2}) :=
      fun ℓ => (P2.filter (fun S => (mkDir i S).1 ≤ ℓ.1)).offDiag
    have hpairs_card : ∀ ℓ : PGHyperplane 2 F, (pairsOn ℓ).card = cnt i ℓ * (cnt i ℓ - 1) := by
      intro ℓ
      rw [Finset.offDiag_card]
      have hfilt : (P2.filter (fun S => (mkDir i S).1 ≤ ℓ.1)).card = cnt i ℓ := by
        dsimp [cnt, D]
        rw [← Finset.card_image_of_injective _ (hmkDir_inj i)]
        congr 1; ext p
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨S, ⟨hS, hle⟩, rfl⟩; exact ⟨⟨S, hS, rfl⟩, hle⟩
        · rintro ⟨⟨S, hS, rfl⟩, hle⟩; exact ⟨S, ⟨hS, hle⟩, rfl⟩
      rw [hfilt, Nat.mul_sub_left_distrib, mul_one]
    -- The sets `pairsOn ℓ` are pairwise disjoint across distinct `ℓ` (two distinct points determine a unique line!)
    have hpairs_disj : Set.PairwiseDisjoint (Finset.univ.filter isMixed : Set (PGHyperplane 2 F)) pairsOn := by
      intro ℓ1 _ ℓ2 _ hne12
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨S1, S2⟩ h1 h2
      rcases Finset.mem_offDiag.mp h1 with ⟨h1a, h1b, hS12⟩
      rcases Finset.mem_offDiag.mp h2 with ⟨h2a, h2b, _⟩
      have hpt_ne : mkDir i S1 ≠ mkDir i S2 := fun h => hS12 (hmkDir_inj i h)
      have heq1 := joinLine_eq_of_le hpt_ne (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h1b).2
      have heq2 := joinLine_eq_of_le hpt_ne (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h2b).2
      exact hne12 (heq1.symm.trans heq2)
    -- Every `(S1, S2) ∈ pairsOn ℓ` for mixed `ℓ` has `Disjoint S1.1 S2.1`!
    -- (If `S1.1` and `S2.1` shared a vertex `u`, then `ℓ` would be the face line `faceLine v i u w z`, which cannot be mixed!)
    let disjPairs := (P2 ×ˢ P2).filter (fun pair => Disjoint pair.1.1 pair.2.1)
    have hbiUnion_sub : (Finset.univ.filter isMixed).biUnion pairsOn ⊆ disjPairs := by
      rintro ⟨S1, S2⟩ hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨ℓ, hℓmix, hpair⟩
      rcases Finset.mem_offDiag.mp hpair with ⟨h1, h2, hS12⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩, ?_⟩
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      -- Both `S1.1` and `S2.1` contain `u`, so `S1.1 = {u, w}`, `S2.1 = {u, z}` with `u, w, z` pairwise distinct!
      rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu1, S1.2] : (S1.1.erase u).card = 1) with ⟨w, hw⟩
      rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu2, S2.2] : (S2.1.erase u).card = 1) with ⟨z, hz⟩
      have huw : u ≠ w := (Finset.ne_of_mem_erase (hw ▸ Finset.mem_singleton_self w)).symm
      have huz : u ≠ z := (Finset.ne_of_mem_erase (hz ▸ Finset.mem_singleton_self z)).symm
      have hS1_eq : S1.1 = {u, w} := by rw [← Finset.insert_erase hu1, hw]
      have hS2_eq : S2.1 = {u, z} := by rw [← Finset.insert_erase hu2, hz]
      have hwz : w ≠ z := fun h => hS12 (Subtype.ext (by rw [hS1_eq, hS2_eq, h]))
      have h1le : edgeDir v i u w ≤ ℓ.1 := by rw [← hmkDir_eq i S1 u w huw hS1_eq]; exact (Finset.mem_filter.mp h1).2
      have h2le : edgeDir v i u z ≤ ℓ.1 := by rw [← hmkDir_eq i S2 u z huz hS2_eq]; exact (Finset.mem_filter.mp h2).2
      -- Therefore `ℓ.1 = faceLine v i u w z`!
      have hℓ_eq : faceLine v i u w z = ℓ.1 := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [faceLine, Submodule.span_le]
          rintro _ (rfl | rfl)
          · exact h1le (Submodule.subset_span (Set.mem_singleton _))
          · exact h2le (Submodule.subset_span (Set.mem_singleton _))
        · have hli := hgeom.no_3_collinear i u w z huw huz hwz
          have hsp : faceLine v i u w z = Submodule.span F (Set.range ![v i w - v i u, v i z - v i u]) := by
            dsimp [faceLine]; congr 1; ext x; simp; tauto
          rw [hsp, finrank_span_eq_card hli, Fintype.card_fin, ℓ.2]
      -- Since `ℓ` is mixed, some `j ≠ i` has a point `pj ∈ D j` on `ℓ`, contradicting `face_avoids_other`!
      rcases (Finset.mem_filter.mp hℓmix).2 with ⟨i1, i2, hi12, h1p, h2p⟩
      have hex_j : ∃ j : Fin g, j ≠ i ∧ 0 < cnt j ℓ := by
        by_cases h1i : i1 = i
        · exact ⟨i2, h1i ▸ hi12.symm, h2p⟩
        · exact ⟨i1, h1i, h1p⟩
      rcases hex_j with ⟨j, hji, hjpos⟩
      rcases Finset.card_pos.mp hjpos with ⟨pj, hpj⟩
      rcases Finset.mem_filter.mp hpj with ⟨hpjD, hpjle⟩
      rcases Finset.mem_image.mp hpjD with ⟨Sj, _, rfl⟩
      rcases Finset.card_eq_two.mp Sj.2 with ⟨u', w', huw', hSj⟩
      rw [hmkDir_eq j Sj u' w' huw' hSj, edgeDir, Submodule.span_singleton_le_iff_mem, ← hℓ_eq,
          faceLine, Submodule.mem_span_pair] at hpjle
      rcases hpjle with ⟨α, β, hαβ⟩
      have hli := hgeom.face_avoids_other i j hji.symm u w z huw huz hwz u' w' huw'
      have := (Fintype.linearIndependent_iff.mp hli) ![α, β, -1] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hαβ]; module) 2
      simp at this
    -- Cardinality of `disjPairs` is `B * C(r - 2, 2)`
    have hdisjPairs_card : disjPairs.card = B * Nat.choose (r - 2) 2 := by
      have h1 : disjPairs.card = ∑ S1 ∈ P2, (P2.filter (fun S2 => Disjoint S1.1 S2.1)).card := by
        dsimp [disjPairs]
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun S1 _ => ?_
        rw [Finset.card_filter]
      rw [h1]
      have hterm : ∀ S1 ∈ P2, (P2.filter (fun S2 => Disjoint S1.1 S2.1)).card = Nat.choose (r - 2) 2 := by
        intro S1 _
        have heq : (P2.filter (fun S2 => Disjoint S1.1 S2.1)).image Subtype.val =
            (Finset.univ \ S1.1).powersetCard 2 := by
          ext T
          simp only [Finset.mem_image, Finset.mem_filter, P2, Finset.mem_map, Finset.mem_attach,
            Function.Embedding.coeFn_mk, true_and, Subtype.exists, Finset.mem_powersetCard]
          constructor
          · rintro ⟨S2, hS2card, ⟨⟨_, _, hT⟩, hdisj⟩, rfl⟩
            refine ⟨fun c hc => Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, fun hc1 =>
              Finset.disjoint_left.mp hdisj hc1 hc⟩, hS2card⟩
          · rintro ⟨hTsub, hTcard⟩
            refine ⟨T, hTcard, ⟨⟨T, ⟨Finset.subset_univ _, hTcard⟩, rfl⟩,
              Finset.disjoint_left.mpr fun c hc1 hc2 => (Finset.mem_sdiff.mp (hTsub hc2)).2 hc1⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, heq, Finset.card_powersetCard,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, S1.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hP2card : P2.card = B := by
        simp [P2, B, Finset.card_powersetCard]
      rw [hP2card]
    calc ∑ ℓ ∈ Finset.univ.filter isMixed, cnt i ℓ * (cnt i ℓ - 1)
        = ∑ ℓ ∈ Finset.univ.filter isMixed, (pairsOn ℓ).card :=
          Finset.sum_congr rfl fun ℓ _ => (hpairs_card ℓ).symm
      _ = ((Finset.univ.filter isMixed).biUnion pairsOn).card :=
          (Finset.card_biUnion hpairs_disj).symm
      _ ≤ disjPairs.card := Finset.card_le_card hbiUnion_sub
      _ = B * Nat.choose (r - 2) 2 := hdisjPairs_card
  -- Combine everything and cancel `g * B > 0`!
  have hloss_ub : ∑ i : Fin g, ∑ p ∈ D i,
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => p.1 ≤ ℓ.1 ∧ isMixed ℓ),
        (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1) ≤ g * B * Nat.choose (r - 2) 2 := by
    rw [hloss_swap]
    calc ∑ ℓ ∈ Finset.univ.filter isMixed, ∑ i : Fin g, cnt i ℓ * (∑ j ∈ Finset.univ.erase i, cnt j ℓ - 1)
        ≤ ∑ ℓ ∈ Finset.univ.filter isMixed, ∑ i : Fin g, cnt i ℓ * (cnt i ℓ - 1) :=
          Finset.sum_le_sum hloss_per_line
      _ = ∑ i : Fin g, ∑ ℓ ∈ Finset.univ.filter isMixed, cnt i ℓ * (cnt i ℓ - 1) := Finset.sum_comm
      _ ≤ ∑ _i : Fin g, B * Nat.choose (r - 2) 2 := Finset.sum_le_sum fun i _ => hgroup_disj_pairs i
      _ = g * B * Nat.choose (r - 2) 2 := by simp [mul_assoc]
  have hcomb : g * B * ((r - 2) + (g - 1) * B) ≤ g * B * ((q + 1) + Nat.choose (r - 2) 2) := by
    have := Nat.add_le_add_left hloss_ub (g * B * (q + 1))
    linarith [hsum_all]
  have hgB_pos : 0 < g * B := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hcancel : (r - 2) + (g - 1) * B ≤ (q + 1) + Nat.choose (r - 2) 2 :=
    Nat.le_of_mul_le_mul_left hcomb hgB_pos
  have hBdiff := choose_two_sub_choose_sub_two hr
  have hg_split : (g - 1) * B = (g - 2) * B + B := by
    have : g - 1 = (g - 2) + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  rw [hg_split] at hcancel
  dsimp only [q, B] at hcancel
  omega

/-- **Theorem 5(a) corollary for `r = 4`** (Eq. (20)):
For `g ≥ 2`, `q*(4g, 4, 3, 1) ≥ 6g - 5`. -/
theorem thm5a_r4_lb {q g : ℕ} (hg : 2 ≤ g) (hex : ExistsMRLRC q g 4 3 1) :
    6 * g - 5 ≤ q := by
  have hpp := isPrimePow_of_existsMRLRC hex
  rcases hex with ⟨F, hF, hFin, rfl, L, G, hMR⟩
  have hlb := thm5a_doubled_linear_lb hg (by omega) (by omega) hMR
  have hc42 : Nat.choose 4 2 = 6 := by decide
  rw [hc42] at hlb
  -- `hlb : (g - 2) * 6 + 12 - 6 ≤ q`, i.e., `6 * (g - 1) ≤ q`
  have h6 : 6 * (g - 1) ≤ Fintype.card F := by omega
  by_contra hlt
  have heq : Fintype.card F = 6 * (g - 1) := by omega
  rw [heq] at hpp
  exact not_isPrimePow_six_mul (k := g - 1) (by omega) hpp

/-- A set `A ⊂ PG(2, F)` of `3g` points partitioned into `g` matching collinear triples
(with no other collinear triple in `A`). -/
structure MatchingCollinearTriples (F : Type*) [Field F] (g : ℕ) (A : Finset (PGPoint 2 F)) : Prop where
  card_eq : A.card = 3 * g
  triples : ∃ L : Fin g → PGHyperplane 2 F,
    Function.Injective L ∧
    (∀ i : Fin g, (A.filter (fun p => p.1 ≤ (L i).1)).card = 3) ∧
    (∀ i j : Fin g, i ≠ j → Disjoint (A.filter (fun p => p.1 ≤ (L i).1)) (A.filter (fun p => p.1 ≤ (L j).1))) ∧
    (∀ ℓ : PGHyperplane 2 F, (∀ i : Fin g, ℓ ≠ L i) → (A.filter (fun p => p.1 ≤ ℓ.1)).card ≤ 2)

/-- **Theorem 5(b)** (5-line parity proof for `r = 3`):
If `A ⊂ PG(2, q)` has `3g` points (`g ≥ 2`) partitioned into `g` matching collinear triples
and `3g = q + 3`, then `q = 3` and `g = 2`. -/
theorem thm5b_r3_parity_obstruction {F : Type*} [Field F] [Fintype F] {g : ℕ}
    (hg : 2 ≤ g) {A : Finset (PGPoint 2 F)} (hM : MatchingCollinearTriples F g A)
    (heq : 3 * g = Fintype.card F + 3) :
    Fintype.card F = 3 ∧ g = 2 := by
  letI : Fintype (PGPoint 2 F) := Fintype.ofFinite _
  letI : Fintype (PGHyperplane 2 F) := Fintype.ofFinite _
  let q := Fintype.card F
  rcases hM.triples with ⟨L, hLinj, hL3, hLdisj, hLother⟩
  let Lset : Finset (PGHyperplane 2 F) := Finset.univ.image L
  have hLset_card : Lset.card = g := by
    rw [Finset.card_image_of_injective _ hLinj, Finset.card_univ, Fintype.card_fin]
  -- Every `p ∈ A` lies on a unique `L i` (since the `g` disjoint 3-subsets have total card `3g = |A|`)
  have hA_part : Finset.univ.biUnion (fun i : Fin g => A.filter (fun p => p.1 ≤ (L i).1)) = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpA⟩; exact (Finset.mem_filter.mp hpA).1
    · rw [Finset.card_biUnion (fun i _ j _ hij => hLdisj i j hij)]
      simp [hL3, hM.card_eq, mul_comm]
  -- Every line `ℓ` meets `A` in `0, 2, or 3` points (no tangents, because `3g = q + 3`!)
  have hno_tangent : ∀ ℓ : PGHyperplane 2 F, (A.filter (fun p => p.1 ≤ ℓ.1)).card ≠ 1 := by
    intro ℓ h1
    rcases Finset.card_eq_one.mp h1 with ⟨p, hp⟩
    have hp_mem : p ∈ A.filter (fun p => p.1 ≤ ℓ.1) := hp ▸ Finset.mem_singleton_self p
    have hpA : p ∈ A := (Finset.mem_filter.mp hp_mem).1
    have hp_on_ℓ : p.1 ≤ ℓ.1 := (Finset.mem_filter.mp hp_mem).2
    -- Find the unique `i` with `p ∈ A.filter (· ≤ L i)`
    have hp_bi : p ∈ Finset.univ.biUnion (fun i : Fin g => A.filter (fun p => p.1 ≤ (L i).1)) := by
      rw [hA_part]; exact hpA
    rcases Finset.mem_biUnion.mp hp_bi with ⟨i, _, hpi⟩
    have hp_on_Li : p.1 ≤ (L i).1 := (Finset.mem_filter.mp hpi).2
    -- Every other point `p' ∈ A \ (A ∩ L i)` (`3g - 3 = q` points!) determines a distinct 2-secant through `p`!
    let remA := A \ (A.filter (fun x => x.1 ≤ (L i).1))
    have hremA_card : remA.card = q := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hM.card_eq, hL3 i]
      omega
    -- Map `p' ∈ remA` to `joinLine (p ≠ p')` (a line through `p` distinct from `L i` and `ℓ`!)
    have hp_not_rem : ∀ p' ∈ remA, p ≠ p' := fun p' hp' h =>
      (Finset.mem_sdiff.mp hp').2 (h ▸ hpi)
    let fSec : {p' // p' ∈ remA} → PGHyperplane 2 F := fun p' => joinLine (hp_not_rem p'.1 p'.2)
    have hfSec_inj : Function.Injective fSec := by
      intro p1 p2 hline
      by_contra hne
      have hℓ' : fSec p1 ∉ Lset := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        have hji : j ≠ i := by
          intro heq'; subst heq'
          have : p1.1.1 ≤ (L j).1 := by rw [hj]; exact le_sup_right
          exact (Finset.mem_sdiff.mp p1.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p1.2).1, this⟩)
        exact Finset.disjoint_left.mp (hLdisj i j hji.symm) hpi
          (Finset.mem_filter.mpr ⟨hpA, by rw [hj]; exact le_sup_left⟩)
      have hle2 := hLother (fSec p1) (fun j hj => hℓ' (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩))
      have hsub3 : ({p, p1.1, p2.1} : Finset (PGPoint 2 F)) ⊆ A.filter (fun x => x.1 ≤ (fSec p1).1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hpA, le_sup_left⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p1.2).1, le_sup_right⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p2.2).1, by rw [hline]; exact le_sup_right⟩
      have hcard3 : ({p, p1.1, p2.1} : Finset (PGPoint 2 F)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hp_not_rem p1.1 p1.2, hp_not_rem p2.1 p2.2]),
          Finset.card_pair (fun h => hne (Subtype.ext h))]
      have := Finset.card_le_card hsub3; omega
    -- Now `L i`, `ℓ`, and the `q` lines `fSec p'` are `q + 2` distinct lines through `p`, exceeding `q + 1`!
    let linesP := Finset.univ.filter (fun ℓ' : PGHyperplane 2 F => p.1 ≤ ℓ'.1)
    have hlinesP_card : linesP.card = q + 1 := by
      rw [card_hyperplanes_through_point]; simp [pgD, Finset.sum_range_succ, add_comm, q]
    let img := remA.attach.image fSec
    have himg_card : img.card = q := by rw [Finset.card_image_of_injective _ hfSec_inj, Finset.card_attach, hremA_card]
    have hLi_not_img : L i ∉ img := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨p', _, h⟩
      have : p'.1.1 ≤ (L i).1 := by rw [← h]; exact le_sup_right
      exact (Finset.mem_sdiff.mp p'.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p'.2).1, this⟩)
    have hℓ_not_img : ℓ ∉ img := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨p', _, h⟩
      have hp'on : p'.1 ∈ A.filter (fun x => x.1 ≤ ℓ.1) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p'.2).1, by rw [← h]; exact le_sup_right⟩
      rw [hp, Finset.mem_singleton] at hp'on
      exact hp_not_rem p'.1 p'.2 hp'on.symm
    have hℓ_ne_Li : ℓ ≠ L i := fun h => by rw [h, hL3 i] at h1; omega
    have hsub_all : insert ℓ (insert (L i) img) ⊆ linesP := by
      intro ℓ' hℓ'; simp only [Finset.mem_insert] at hℓ'
      rcases hℓ' with rfl | rfl | hmem
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_on_ℓ⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_on_Li⟩
      · rcases Finset.mem_image.mp hmem with ⟨_, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_sup_left⟩
    have hcard_all : (insert ℓ (insert (L i) img)).card = q + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hℓ_ne_Li, hℓ_not_img]),
        Finset.card_insert_of_notMem hLi_not_img, himg_card]
    have := Finset.card_le_card hsub_all
    omega
  -- External points `E = PG(2, F) \ A`, `|E| = q^2 + q + 1 - (q + 3) = q^2 - 2`
  let E : Finset (PGPoint 2 F) := Finset.univ \ A
  have hE_card : E.card = q ^ 2 - 2 := by
    have hN : (Finset.univ : Finset (PGPoint 2 F)).card = q ^ 2 + q + 1 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_PGPoint]
      simp [pgN, Finset.sum_range_succ, q]; ring
    rw [Finset.card_sdiff, Finset.inter_univ, hN, hM.card_eq]
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have : 2 ≤ q ^ 2 := by nlinarith
    omega
  -- For each `Q ∈ E`, let `xQ` = # of 3-secants (`Lset`) through `Q`, `yQ` = # of 2-secants through `Q`
  let xQ : PGPoint 2 F → ℕ := fun Q => (Lset.filter (fun ℓ => Q.1 ≤ ℓ.1)).card
  let yQ : PGPoint 2 F → ℕ := fun Q => (Finset.univ.filter (fun ℓ : PGHyperplane 2 F =>
    Q.1 ≤ ℓ.1 ∧ (A.filter (fun p => p.1 ≤ ℓ.1)).card = 2)).card
  -- Partition `A` along the lines through `Q ∈ E`: `3 * xQ Q + 2 * yQ Q = 3 * g`!
  have hpartQ : ∀ Q ∈ E, 3 * xQ Q + 2 * yQ Q = 3 * g := by
    intro Q hQ
    have hQnotA : Q ∉ A := (Finset.mem_sdiff.mp hQ).2
    -- Every `p ∈ A` lies on a unique line through `Q` (`joinLine (Q ≠ p)`)
    have hsum : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => Q.1 ≤ ℓ.1),
        (A.filter (fun p => p.1 ≤ ℓ.1)).card = A.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hterm : ∀ p ∈ A, ∑ ℓ ∈ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => Q.1 ≤ ℓ.1),
          (if p.1 ≤ ℓ.1 then 1 else 0) = 1 := by
        intro p hp
        have hQp : Q ≠ p := fun h => hQnotA (h ▸ hp)
        rw [Finset.sum_eq_single (joinLine hQp)]
        · simp [joinLine, le_sup_right]
        · intro ℓ hℓ hne_ℓ
          have hnot : ¬ (p.1 ≤ ℓ.1) := fun hle =>
            hne_ℓ (joinLine_eq_of_le hQp (Finset.mem_filter.mp hℓ).2 hle).symm
          simp [hnot]
        · intro h
          have hmem : joinLine hQp ∈ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => Q.1 ≤ ℓ.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_sup_left⟩
          exact absurd hmem h
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
    -- Every line through `Q` has `|A ∩ ℓ| ∈ {0, 2, 3}`, with `3` iff `ℓ ∈ Lset`!
    have hsplit : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : PGHyperplane 2 F => Q.1 ≤ ℓ.1),
        (A.filter (fun p => p.1 ≤ ℓ.1)).card = 3 * xQ Q + 2 * yQ Q := by
      have hcase : ∀ ℓ : PGHyperplane 2 F,
          (A.filter (fun p => p.1 ≤ ℓ.1)).card =
          (if ℓ ∈ Lset then 3 else 0) + (if (A.filter (fun p => p.1 ≤ ℓ.1)).card = 2 then 2 else 0) := by
        intro ℓ
        by_cases hL : ℓ ∈ Lset
        · rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩
          simp [hL, hL3 i]
        · have hle2 := hLother ℓ fun i hi => hL (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
          have hne1 := hno_tangent ℓ
          simp only [hL, ↓reduceIte, zero_add]
          split_ifs with h2
          · exact h2
          · omega
      rw [Finset.sum_congr rfl fun ℓ _ => hcase ℓ, Finset.sum_add_distrib]
      congr 1
      · dsimp [xQ]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        congr 2; ext ℓ; simp [and_comm]
      · dsimp [yQ]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        congr 2; ext ℓ; simp
    rw [← hsplit, hsum, hM.card_eq]
  -- Parity: `xQ Q ≡ g (mod 2)` for every `Q ∈ E`!
  have hparity : ∀ Q ∈ E, xQ Q % 2 = g % 2 := by
    intro Q hQ; have := hpartQ Q hQ; omega
  -- Double count incidences of `Lset` with `E`: `∑_{Q ∈ E} xQ Q = g * (q - 2)`
  have hsum_x : ∑ Q ∈ E, xQ Q = g * (q - 2) := by
    dsimp [xQ]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hterm : ∀ ℓ ∈ Lset, ∑ Q ∈ E, (if Q.1 ≤ ℓ.1 then 1 else 0) = q - 2 := by
      intro ℓ hℓ
      rcases Finset.mem_image.mp hℓ with ⟨i, _, rfl⟩
      rw [← Finset.card_filter]
      have hsplit : (Finset.univ.filter (fun p : PGPoint 2 F => p.1 ≤ (L i).1)).card =
          (A.filter (fun p => p.1 ≤ (L i).1)).card + (E.filter (fun p => p.1 ≤ (L i).1)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, E,
            Finset.mem_sdiff]; tauto
        · rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      rw [card_points_on_line, hL3 i] at hsplit
      change q + 1 = 3 + (E.filter (fun p => p.1 ≤ (L i).1)).card at hsplit
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hLset_card, smul_eq_mul]
  -- Double count ordered pairs of distinct lines in `Lset` meeting in `E`: `∑_{Q ∈ E} xQ Q * (xQ Q - 1) = g * (g - 1)`
  have hsum_xx : ∑ Q ∈ E, xQ Q * (xQ Q - 1) = g * (g - 1) := by
    have hcard_off : ∀ Q ∈ E, xQ Q * (xQ Q - 1) = (Lset.filter (fun ℓ => Q.1 ≤ ℓ.1)).offDiag.card := fun Q _ => by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [Finset.sum_congr rfl hcard_off]
    -- The `offDiag` sets are pairwise disjoint across `Q ∈ E` and their union is `Lset.offDiag`!
    -- (Because no two distinct lines of `Lset` intersect inside `A`, by `hLdisj`!)
    rw [← Finset.card_biUnion]
    · have hunion : E.biUnion (fun Q => (Lset.filter (fun ℓ => Q.1 ≤ ℓ.1)).offDiag) = Lset.offDiag := by
        ext ⟨ℓ1, ℓ2⟩
        simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, ⟨h1, _⟩, ⟨h2, _⟩, hne⟩; exact ⟨h1, h2, hne⟩
        · rintro ⟨h1, h2, hne⟩
          let Q := meetPoint hne
          have hQnotA : Q ∉ A := by
            intro hQA
            rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨i2, _, rfl⟩
            have hi12 : i1 ≠ i2 := fun h => hne (by rw [h])
            exact Finset.disjoint_left.mp (hLdisj i1 i2 hi12)
              (Finset.mem_filter.mpr ⟨hQA, inf_le_left⟩)
              (Finset.mem_filter.mpr ⟨hQA, inf_le_right⟩)
          exact ⟨Q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ Q, hQnotA⟩,
            ⟨h1, inf_le_left⟩, ⟨h2, inf_le_right⟩, hne⟩
      rw [hunion, Finset.offDiag_card, hLset_card, Nat.mul_sub_left_distrib, mul_one]
    · intro Q1 _ Q2 _ hQne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨ℓ1, ℓ2⟩ h1 h2
      rcases Finset.mem_offDiag.mp h1 with ⟨h1a, h1b, hne⟩
      rcases Finset.mem_offDiag.mp h2 with ⟨h2a, h2b, _⟩
      have heq1 := meetPoint_eq_of_le hne (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h1b).2
      have heq2 := meetPoint_eq_of_le hne (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h2b).2
      exact hQne (heq1.symm.trans heq2)
  -- Final 5-line parity split!
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  by_cases hodd : g % 2 = 1
  · -- Odd `g`: `xQ Q ≥ 1` for all `Q ∈ E`, so `g(q - 2) ≥ q^2 - 2`, impossible!
    have hge1 : ∀ Q ∈ E, 1 ≤ xQ Q := fun Q hQ => by have := hparity Q hQ; omega
    have hbound : E.card ≤ ∑ Q ∈ E, xQ Q := by
      calc E.card = ∑ _Q ∈ E, 1 := by simp
        _ ≤ ∑ Q ∈ E, xQ Q := Finset.sum_le_sum hge1
    rw [hE_card, hsum_x] at hbound
    have hq2' : 2 ≤ q := hq2
    zify [hq2', show 2 ≤ q ^ 2 by nlinarith] at hbound heq
    nlinarith
  · -- Even `g`: `xQ Q` is even, so `xQ Q ≤ xQ Q * (xQ Q - 1)` pointwise, giving `g(q - 2) ≤ g(g - 1)`, so `q ≤ 3`!
    have heven : ∀ Q ∈ E, xQ Q ≤ xQ Q * (xQ Q - 1) := by
      intro Q hQ
      have hp := hparity Q hQ
      have h0 : xQ Q = 0 ∨ 2 ≤ xQ Q := by omega
      rcases h0 with h0 | h2
      · simp [h0]
      · have h1 : 1 ≤ xQ Q - 1 := by omega
        calc xQ Q = xQ Q * 1 := (mul_one _).symm
          _ ≤ xQ Q * (xQ Q - 1) := Nat.mul_le_mul_left _ h1
    have hbound : ∑ Q ∈ E, xQ Q ≤ ∑ Q ∈ E, xQ Q * (xQ Q - 1) := Finset.sum_le_sum heven
    rw [hsum_x, hsum_xx] at hbound
    have hq_le3 : q ≤ 3 := by
      have hg1 : 1 ≤ g := by omega
      zify [hq2, hg1] at hbound heq
      nlinarith
    have hq3 : q = 3 := by omega
    exact ⟨hq3, by omega⟩

/-- **Theorem 5(b)** corollary for MR-LRCs (Eq. (21)):
For every `g ≥ 3`, every `(3g, 3, 3, 1)` MR-LRC over `F_q` satisfies `3g - 2 ≤ q`. -/
theorem thm5b_r3_mrlrc_lb {q g : ℕ} (hg : 3 ≤ g) (hex : ExistsMRLRC q g 3 3 1) :
    3 * g - 2 ≤ q := by
  rcases hex with ⟨F, hF, hFin, rfl, L, G, hMR⟩
  -- First, Theorem 5(a) already gives `3g - 3 ≤ q`!
  have hlb := thm5a_doubled_linear_lb (by omega : 2 ≤ g) le_rfl (by omega) hMR
  have hc32 : Nat.choose 3 2 = 3 := by decide
  rw [hc32] at hlb
  have hge : 3 * g - 3 ≤ Fintype.card F := by omega
  by_contra hlt
  have heq : 3 * g = Fintype.card F + 3 := by omega
  -- Construct the `g` matching collinear triples in `PG(2, F)` from Proposition 2(a)
  rcases prop2a_scale_all_ones (by omega : 2 ≤ g) le_rfl (by omega) hMR with ⟨G', hMR'⟩
  let v : Fin g → Fin 3 → (Fin 3 → F) := fun i j t => G' i t j
  have hgeom : LocalElimGeom v := (prop2a_local_elim_iff (by omega : 2 ≤ g) le_rfl (by omega) v).mp hMR'
  -- For each group `i`, its 3 edge directions lie on the face line `L i = faceLine v i 0 1 2`!
  let p01 : Fin g → PGPoint 2 F := fun i => ⟨edgeDir v i 0 1, finrank_span_singleton (edgeDir_ne_zero le_rfl hgeom i (by decide))⟩
  let p02 : Fin g → PGPoint 2 F := fun i => ⟨edgeDir v i 0 2, finrank_span_singleton (edgeDir_ne_zero le_rfl hgeom i (by decide))⟩
  let p12 : Fin g → PGPoint 2 F := fun i => ⟨edgeDir v i 1 2, finrank_span_singleton (edgeDir_ne_zero le_rfl hgeom i (by decide))⟩
  let D : Fin g → Finset (PGPoint 2 F) := fun i => {p01 i, p02 i, p12 i}
  have hD_card : ∀ i : Fin g, (D i).card = 3 := by
    intro i
    have h12 : p01 i ≠ p02 i := by
      intro h; have hmem : v i 2 - v i 0 ∈ Submodule.span F {v i 1 - v i 0} := by
        have := congrArg Subtype.val h; dsimp [p01, p02, edgeDir] at this
        rw [this]; exact Submodule.subset_span (Set.mem_singleton _)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
      have hli := hgeom.no_3_collinear i 0 1 2 (by decide) (by decide) (by decide)
      have := (Fintype.linearIndependent_iff.mp hli) ![α, -1] (by simp [Fin.sum_univ_two, hα]) 1
      simp at this
    have h13 : p01 i ≠ p12 i := by
      intro h; have hmem : v i 2 - v i 1 ∈ Submodule.span F {v i 1 - v i 0} := by
        have := congrArg Subtype.val h; dsimp [p01, p12, edgeDir] at this
        rw [this]; exact Submodule.subset_span (Set.mem_singleton _)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
      have hli := hgeom.no_3_collinear i 0 1 2 (by decide) (by decide) (by decide)
      have := (Fintype.linearIndependent_iff.mp hli) ![α + 1, -1] (by
        have : (α + 1) • (v i 1 - v i 0) + (-1 : F) • (v i 2 - v i 0) = 0 := by
          have : v i 2 - v i 1 = (v i 2 - v i 0) - (v i 1 - v i 0) := by abel
          rw [this] at hα; rw [add_smul, one_smul, hα]; module
        simpa [Fin.sum_univ_two] using this) 1
      simp at this
    have h23 : p02 i ≠ p12 i := by
      intro h; have hmem : v i 2 - v i 1 ∈ Submodule.span F {v i 2 - v i 0} := by
        have := congrArg Subtype.val h; dsimp [p02, p12, edgeDir] at this
        rw [this]; exact Submodule.subset_span (Set.mem_singleton _)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
      have hli := hgeom.no_3_collinear i 0 1 2 (by decide) (by decide) (by decide)
      have := (Fintype.linearIndependent_iff.mp hli) ![1, α - 1] (by
        have : (1 : F) • (v i 1 - v i 0) + (α - 1) • (v i 2 - v i 0) = 0 := by
          have : v i 2 - v i 1 = (v i 2 - v i 0) - (v i 1 - v i 0) := by abel
          rw [this] at hα; rw [sub_smul, one_smul, hα]; module
        simpa [Fin.sum_univ_two] using this) 0
      simp at this
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  let lineOf : Fin g → PGHyperplane 2 F := fun i =>
    ⟨faceLine v i 0 1 2, by
      have hli := hgeom.no_3_collinear i 0 1 2 (by decide) (by decide) (by decide)
      have hsp : faceLine v i 0 1 2 = Submodule.span F (Set.range ![v i 1 - v i 0, v i 2 - v i 0]) := by
        dsimp [faceLine]; congr 1; ext x; simp; tauto
      rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]⟩
  have hD_on_line : ∀ i : Fin g, ∀ p ∈ D i, p.1 ≤ (lineOf i).1 := by
    intro i p hp
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · dsimp only [p01, edgeDir, lineOf, faceLine]
      rw [Submodule.span_singleton_le_iff_mem]; exact Submodule.subset_span (by simp)
    · dsimp only [p02, edgeDir, lineOf, faceLine]
      rw [Submodule.span_singleton_le_iff_mem]; exact Submodule.subset_span (by simp)
    · dsimp only [p12, edgeDir, lineOf, faceLine]
      rw [Submodule.span_singleton_le_iff_mem]
      have : v i 2 - v i 1 = (v i 2 - v i 0) - (v i 1 - v i 0) := by abel
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
  have hD_avoid : ∀ i j : Fin g, i ≠ j → ∀ p ∈ D j, ¬ (p.1 ≤ (lineOf i).1) := by
    intro i j hij p hp hle
    have hcheck : ∀ u w : Fin 3, u ≠ w → edgeDir v j u w ≤ (lineOf i).1 → False := by
      intro u w huw hsub
      have hmem : v j w - v j u ∈ faceLine v i 0 1 2 := hsub (Submodule.subset_span (Set.mem_singleton _))
      rw [faceLine, Submodule.mem_span_pair] at hmem
      rcases hmem with ⟨α, β, hαβ⟩
      have hli := hgeom.face_avoids_other i j hij 0 1 2 (by decide) (by decide) (by decide) u w huw
      have := (Fintype.linearIndependent_iff.mp hli) ![α, β, -1] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hαβ]; module) 2
      simp at this
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hcheck 0 1 (by decide) hle
    · exact hcheck 0 2 (by decide) hle
    · exact hcheck 1 2 (by decide) hle
  have hD_disj : ∀ i j : Fin g, i ≠ j → Disjoint (D i) (D j) := fun i j hij =>
    Finset.disjoint_left.mpr fun p hpi hpj => hD_avoid i j hij p hpj (hD_on_line i p hpi)
  let A : Finset (PGPoint 2 F) := Finset.univ.biUnion D
  have hMCT : MatchingCollinearTriples F g A := by
    refine ⟨by rw [Finset.card_biUnion (fun i _ j _ hij => hD_disj i j hij)]; simp [hD_card, mul_comm],
      lineOf, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      by_contra hne_ij
      have hp0 := hD_on_line i (p01 i) (by simp [D])
      rw [hij] at hp0
      exact hD_avoid j i (Ne.symm hne_ij) (p01 i) (by simp [D]) hp0
    · intro i
      have heqA : A.filter (fun p => p.1 ≤ (lineOf i).1) = D i := by
        ext p; simp only [Finset.mem_filter, A, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, hpj⟩, hle⟩
          by_cases hji : j = i
          · subst hji; exact hpj
          · exact absurd hle (hD_avoid i j (Ne.symm hji) p hpj)
        · intro hpi; exact ⟨⟨i, hpi⟩, hD_on_line i p hpi⟩
      rw [heqA, hD_card i]
    · intro i j hij
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).1 with ⟨k, _, hpk⟩
      by_cases hki : k = i
      · subst hki; exact hD_avoid j k hij.symm p hpk (Finset.mem_filter.mp h2).2
      · exact hD_avoid i k (Ne.symm hki) p hpk (Finset.mem_filter.mp h1).2
    · intro ℓ hℓ_ne
      by_contra hgt
      push Not at hgt
      -- Pick 3 distinct points `p1, p2, p3 ∈ A.filter (· ≤ ℓ)`
      rcases Finset.exists_subset_card_eq (show 3 ≤ (A.filter (fun p => p.1 ≤ ℓ.1)).card by omega) with ⟨S3, hS3sub, hS3card⟩
      rcases Finset.card_pos.mp (by omega : 0 < S3.card) with ⟨p1, hp1⟩
      rcases Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hp1, hS3card] : (S3.erase p1).card = 2) with ⟨p2, p3, hp23, h23eq⟩
      have hp12 : p1 ≠ p2 := (Finset.ne_of_mem_erase (h23eq ▸ Finset.mem_insert_self p2 {p3})).symm
      have hp13 : p1 ≠ p3 := (Finset.ne_of_mem_erase (h23eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p3))).symm
      have hp1f := hS3sub hp1
      have hp2f := hS3sub (Finset.mem_of_mem_erase (h23eq ▸ Finset.mem_insert_self p2 {p3}))
      have hp3f := hS3sub (Finset.mem_of_mem_erase (h23eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p3)))
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hp1f).1 with ⟨i1, _, hi1⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hp2f).1 with ⟨i2, _, hi2⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hp3f).1 with ⟨i3, _, hi3⟩
      -- If any two of `i1, i2, i3` coincide, then `ℓ` contains two distinct points of that `D i`, forcing `ℓ = lineOf i`, contradiction!
      have hne_pair : ∀ (a b : PGPoint 2 F) (i : Fin g), a ≠ b → a ∈ D i → b ∈ D i →
          a.1 ≤ ℓ.1 → b.1 ≤ ℓ.1 → False := fun a b i hab ha hb hla hlb =>
        hℓ_ne i ((joinLine_eq_of_le hab hla hlb).symm.trans (joinLine_eq_of_le hab (hD_on_line i a ha) (hD_on_line i b hb)))
      have hi12 : i1 ≠ i2 := fun h => hne_pair p1 p2 i1 hp12 hi1 (h ▸ hi2) (Finset.mem_filter.mp hp1f).2 (Finset.mem_filter.mp hp2f).2
      have hi13 : i1 ≠ i3 := fun h => hne_pair p1 p3 i1 hp13 hi1 (h ▸ hi3) (Finset.mem_filter.mp hp1f).2 (Finset.mem_filter.mp hp3f).2
      have hi23 : i2 ≠ i3 := fun h => hne_pair p2 p3 i2 hp23 hi2 (h ▸ hi3) (Finset.mem_filter.mp hp2f).2 (Finset.mem_filter.mp hp3f).2
      -- So `i1, i2, i3` are pairwise distinct, contradicting `no_3_group_collinear`!
      have hvec : ∀ (i : Fin g) (p : PGPoint 2 F), p ∈ D i → ∃ u w : Fin 3, u ≠ w ∧ p.1 = edgeDir v i u w := by
        intro i p hp; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, 1, by decide, rfl⟩
        · exact ⟨0, 2, by decide, rfl⟩
        · exact ⟨1, 2, by decide, rfl⟩
      rcases hvec i1 p1 hi1 with ⟨u1, w1, huw1, h1e⟩
      rcases hvec i2 p2 hi2 with ⟨u2, w2, huw2, h2e⟩
      rcases hvec i3 p3 hi3 with ⟨u3, w3, huw3, h3e⟩
      have hli := hgeom.no_3_group_collinear i1 i2 i3 hi12 hi13 hi23 u1 w1 u2 w2 u3 w3 huw1 huw2 huw3
      have hsp_le : Submodule.span F (Set.range ![v i1 w1 - v i1 u1, v i2 w2 - v i2 u2, v i3 w3 - v i3 u3]) ≤ ℓ.1 := by
        rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
        fin_cases idx
        · exact (h1e ▸ (Finset.mem_filter.mp hp1f).2) (Submodule.subset_span (Set.mem_singleton _))
        · exact (h2e ▸ (Finset.mem_filter.mp hp2f).2) (Submodule.subset_span (Set.mem_singleton _))
        · exact (h3e ▸ (Finset.mem_filter.mp hp3f).2) (Submodule.subset_span (Set.mem_singleton _))
      have hdim := Submodule.finrank_mono hsp_le
      rw [finrank_span_eq_card hli, Fintype.card_fin, ℓ.2] at hdim
      omega
  have ⟨_, hg2⟩ := thm5b_r3_parity_obstruction (by omega : 2 ≤ g) hMCT heq
  omega

/-- Maximum number `m_3(q)` of matching collinear triples in `PG(2, q)` (Theorem 5(b)). -/
noncomputable def m3 (q : ℕ) : ℕ :=
  sSup {g : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧
    ∃ A : Finset (PGPoint 2 F), MatchingCollinearTriples F g A}

/-- Any set of `g ≥ 1` matching collinear triples in `PG(2, q)` satisfies `3g ≤ q + 3`. -/
lemma matchingCollinearTriples_card_le {F : Type*} [Field F] [Fintype F] {g : ℕ}
    (hg : 1 ≤ g) {A : Finset (PGPoint 2 F)} (hM : MatchingCollinearTriples F g A) :
    3 * g ≤ Fintype.card F + 3 := by
  letI : Fintype (PGPoint 2 F) := Fintype.ofFinite _
  letI : Fintype (PGHyperplane 2 F) := Fintype.ofFinite _
  let q := Fintype.card F
  rcases hM.triples with ⟨L, hLinj, hL3, hLdisj, hLother⟩
  let Lset : Finset (PGHyperplane 2 F) := Finset.univ.image L
  let i0 : Fin g := ⟨0, by omega⟩
  have hTi0_ne : (A.filter (fun p => p.1 ≤ (L i0).1)).Nonempty :=
    Finset.card_pos.mp (by rw [hL3 i0]; omega)
  rcases hTi0_ne with ⟨p, hpi⟩
  have hpA : p ∈ A := (Finset.mem_filter.mp hpi).1
  have hp_on_Li : p.1 ≤ (L i0).1 := (Finset.mem_filter.mp hpi).2
  let remA := A \ (A.filter (fun x => x.1 ≤ (L i0).1))
  have hremA_card : remA.card = 3 * g - 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hM.card_eq, hL3 i0]
  have hp_not_rem : ∀ p' ∈ remA, p ≠ p' := fun p' hp' h =>
    (Finset.mem_sdiff.mp hp').2 (h ▸ hpi)
  let fSec : {p' // p' ∈ remA} → PGHyperplane 2 F := fun p' => joinLine (hp_not_rem p'.1 p'.2)
  have hfSec_inj : Function.Injective fSec := by
    intro p1 p2 hline
    by_contra hne
    have hℓ' : fSec p1 ∉ Lset := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have hji : j ≠ i0 := by
        intro heq'; subst heq'
        have : p1.1.1 ≤ (L i0).1 := by rw [hj]; exact le_sup_right
        exact (Finset.mem_sdiff.mp p1.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p1.2).1, this⟩)
      exact Finset.disjoint_left.mp (hLdisj i0 j hji.symm) hpi
        (Finset.mem_filter.mpr ⟨hpA, by rw [hj]; exact le_sup_left⟩)
    have hle2 := hLother (fSec p1) (fun j hj => hℓ' (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩))
    have hsub3 : ({p, p1.1, p2.1} : Finset (PGPoint 2 F)) ⊆ A.filter (fun x => x.1 ≤ (fSec p1).1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hpA, le_sup_left⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p1.2).1, le_sup_right⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p2.2).1, by rw [hline]; exact le_sup_right⟩
    have hcard3 : ({p, p1.1, p2.1} : Finset (PGPoint 2 F)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hp_not_rem p1.1 p1.2, hp_not_rem p2.1 p2.2]),
        Finset.card_pair (fun h => hne (Subtype.ext h))]
    have := Finset.card_le_card hsub3; omega
  let linesP := Finset.univ.filter (fun ℓ' : PGHyperplane 2 F => p.1 ≤ ℓ'.1)
  have hlinesP_card : linesP.card = q + 1 := by
    rw [card_hyperplanes_through_point]; simp [pgD, Finset.sum_range_succ, add_comm, q]
  let img := remA.attach.image fSec
  have himg_card : img.card = 3 * g - 3 := by
    rw [Finset.card_image_of_injective _ hfSec_inj, Finset.card_attach, hremA_card]
  have hLi_not_img : L i0 ∉ img := by
    intro hmem; rcases Finset.mem_image.mp hmem with ⟨p', _, h⟩
    have : p'.1.1 ≤ (L i0).1 := by rw [← h]; exact le_sup_right
    exact (Finset.mem_sdiff.mp p'.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p'.2).1, this⟩)
  have hsub_all : insert (L i0) img ⊆ linesP := by
    intro ℓ' hℓ'; simp only [Finset.mem_insert] at hℓ'
    rcases hℓ' with rfl | hmem
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_on_Li⟩
    · rcases Finset.mem_image.mp hmem with ⟨_, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_sup_left⟩
  have hcard_all : (insert (L i0) img).card = (3 * g - 3) + 1 := by
    rw [Finset.card_insert_of_notMem hLi_not_img, himg_card]
  have hle := Finset.card_le_card hsub_all
  rw [hcard_all, hlinesP_card] at hle
  omega

/-- **Theorem 5(b)** upper bound on `m_3(q)`:
For every prime power (in fact every `q ≠ 3`), `m_3(q) ≤ ⌊(q + 2) / 3⌋`. -/
theorem thm5b_m3_le {q : ℕ} (hq3 : q ≠ 3) :
    m3 q ≤ (q + 2) / 3 := by
  unfold m3
  apply csSup_le'
  rintro g ⟨F, hF, hFin, rfl, A, hM⟩
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hg2 : 2 ≤ g
  · have hle := matchingCollinearTriples_card_le (by omega : 1 ≤ g) hM
    have hne : 3 * g ≠ Fintype.card F + 3 := by
      intro heq
      have ⟨hcard3, _⟩ := thm5b_r3_parity_obstruction hg2 hM heq
      exact hq3 hcard3
    omega
  · omega

end LinearLb

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
